#!/usr/bin/env bash
# Build this handoff only. Run from any directory using bash.
set -euo pipefail
cd "$(dirname "$0")"
root="$(pwd -P)"
mode="${1:-base}"
case "$mode" in
  base|final) ;;
  *) echo 'Usage: bash verify.sh base|final' >&2; exit 2 ;;
esac
if command -v sha256sum >/dev/null 2>&1; then
  sha256sum -c BASE.sha256
else
  shasum -a 256 -c BASE.sha256
fi
cd "$root/lean"
L="${LEAN_BIN:-lean}"
"$L" --version
build="$(mktemp -d "${TMPDIR:-/tmp}/uf01.XXXXXXXX")"
export LEAN_PATH="$build"
printf 'mode=%s\n' "$mode"
base=(UF_Family UF_Time UF_Model UF_Cycle UF_Geometry UF_Tools UF_BaseCheck)
mods=("${base[@]}")
if [[ "$mode" = final ]]; then
  mods+=(UF_Rows UF_Marks UF_Result UF_Accept Example)
fi
for m in "${mods[@]}"; do
  [[ -f "$m.lean" ]] || { echo "MISSING $m.lean" >&2; exit 3; }
  if LC_ALL=C grep -nE '(^|[^A-Za-z0-9_])(sorry|admit|axiom|native_decide|unsafe|implemented_by|extern|run_tac|run_cmd)([^A-Za-z0-9_]|$)' "$m.lean"; then
    echo "Review unsupported construct in $m.lean (including comments)" >&2
    exit 4
  fi
  printf 'compiling %s\n' "$m"
  "$L" -DwarningAsError=true -o "$build/$m.olean" "$m.lean" 2>&1 | tee "$build/$m.log"
done
# Fail closed if any required audit line is missing or reports unfamiliar axioms.
audit() {
  local log="$1" name line rest
  shift
  for name in "$@"; do
    line="$(grep -F "'$name' " "$log" | grep -E '(does not depend on any axioms|depends on axioms:)' || true)"
    case "$line" in
      "'$name' does not depend on any axioms") continue ;;
      "'$name' depends on axioms: ["*"]") ;;
      *) echo "Audit missing or unexpected for $name" >&2; exit 5 ;;
    esac
    rest="$(printf '%s\n' "$line" | sed -E 's/^.*depends on axioms: \[//;s/\]$//' | tr ',' ' ')"
    for ax in $rest; do
      case "$ax" in
        propext|Classical.choice|Quot.sound) ;;
        *) echo "Review axiom $ax used by $name" >&2; exit 6 ;;
      esac
    done
  done
}
audit "$build/UF_BaseCheck.log" UF.path_iff_pointwise UF.least_iff_squares UF.transfer_split \
  UF.least_transfer UF.positive_iff UF.cycle_iff_closed UF.Layout.cycle_rule UF.Layout.uniform \
  UF.inducedLaw UF.neg_from_bridges UF.pair_from_neg UF.global_from_pairs
if [[ "$mode" = final ]]; then
  audit "$build/UF_Accept.log" UF.row_bridge UF.mark_bridge UF.negative_iff UF.pair_iff \
    UF.least_iff UF.Accept.check_least
  audit "$build/Example.log" UF.Example.disconnected UF.Example.failing UF.Example.path_without_least UF.Example.passing
  echo 'FINAL TYPES AND AXIOM REPORTS OK. Review scope and controls separately.'
else
  echo 'BASE ONLY. Run bash verify.sh final to check the bridges, theorems and example.'
fi
