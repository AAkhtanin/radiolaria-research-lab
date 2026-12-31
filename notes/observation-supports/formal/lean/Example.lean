import UF_Result

/-!
Two binary fields and two rows. Changing just the second cell of row 1
turns a failing table (00, 11) into a passing table (00, 10).
-/

namespace UF.Example

private theorem boolCovered : Covered Bool := by
  refine ⟨[false, true], ?_⟩
  intro i
  cases i <;> simp

def binary (copy : Bool) : Table Bool Bool Bool where
  cell r i := if i then (if copy then r else false) else r
  fields := boolCovered
  rows := boolCovered
  present := ⟨false⟩
  separate _ _ h := h false

-- Agreement on either single column of (00, 11) forces the same row.
-- Agreement on their empty intersection imposes no restriction.
theorem disconnected : ¬ C1 (binary true)
    (AddOne (fun _ => False) false) (AddOne (fun _ => False) true) := by
  intro h
  have path := h false true (by
    rintro i ⟨h₀, h₁⟩
    have e₀ := h₀.resolve_left id
    have e₁ := h₁.resolve_left id
    exact False.elim (Bool.false_ne_true (e₀.symm.trans e₁)))
  have eq : Reach (fun a b : Bool => a = b) false true := by
    refine reachMap ?_ path
    intro a b step
    cases step with
    | inl e => exact e false (.inr rfl)
    | inr e => exact e true (.inr rfl)
  have same : ∀ r : Bool, Reach (fun a b => a = b) false r → false = r := by
    intro r p
    induction p with
    | refl => rfl
    | tail _ e ih => exact ih.trans e
  exact Bool.false_ne_true (same true eq)

theorem failing : ¬ EveryLeast (binary true) intClock := by
  intro all
  have tests := (least_iff _ _).mp all
  exact disconnected (tests (fun _ => False) false true id id Bool.false_ne_true).1

theorem path_without_least :
    ∃ p : Int → Bin Bool, Admissible intClock p ∧
      ¬ HasLeast (Supports (binary true) intClock p) := by
  apply Classical.byContradiction
  intro none
  apply failing
  intro p adm
  exact Classical.byContradiction fun bad => none ⟨p, adm, bad⟩

-- In (00, 10) only the first coordinate matters. At positive time,
-- agreement on the intersection already gives agreement on one view.
-- At nonpositive time, if either view omits that coordinate, the
-- complement forces every related pair to be equal.
private theorem control_pair (I J : View Bool) : Good (binary false) I J := by
  let d := binary false
  apply (pair_iff d intClock I J).mp
  apply (transfer_split d intClock I J).mpr
  have constant : ∀ L : View Bool, ¬ L false → ∀ r s, Agree d L r s := by
    intro L miss r s i hi
    cases i with
    | false => exact False.elim (miss hi)
    | true => rfl
  constructor
  · intro R law hi hj r s meet
    by_cases i : I false
    · by_cases j : J false
      · have e : r = s := meet false ⟨i, j⟩
        exact e ▸ law.1 r
      · exact hj r s (constant J j r s)
    · exact hi r s (constant I i r s)
  · intro R law hi hj
    have diagonal : ∀ L : View Bool, ¬ L false → FixN d L R → R = Dia := by
      intro L miss fixed
      funext r s
      apply propext
      constructor
      · intro rel
        exact ((fixed r s).mpr rel).2 false miss
      · intro eq
        exact (show r = s from eq) ▸ law.1 r
    by_cases i : I false
    · by_cases j : J false
      · intro r s
        constructor
        · intro h
          refine joinLift law (fun _ _ rel => rel) ?_ h.1
          intro u v eq
          have e : u = v := eq false ⟨i, j⟩
          exact e ▸ law.1 u
        · intro h
          exact ⟨.left h, constant _ (fun off => off ⟨i, j⟩) r s⟩
      · rw [diagonal J j hj]
        exact fixDia d _
    · rw [diagonal I i hi]
      exact fixDia d _

theorem passing : EveryLeast (binary false) intClock :=
  (least_iff _ _).mpr (fun _ _ _ _ _ _ => control_pair _ _)

end UF.Example

#print axioms UF.Example.disconnected
#print axioms UF.Example.failing
#print axioms UF.Example.path_without_least
#print axioms UF.Example.passing
