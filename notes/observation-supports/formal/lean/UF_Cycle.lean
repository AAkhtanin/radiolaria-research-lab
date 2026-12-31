import Init

/-!
# Induced cycles and closure inside labelled slices

An edge may belong to several slices. A cycle is covered when one label
works for *all* edges, including the closing edge. No finiteness or
decidable equality is required on the vertex or label type.
-/

namespace UF

inductive Reach {V : Type} (P : V → V → Prop) : V → V → Prop
  | refl (a : V) : Reach P a a
  | tail {a b c : V} : Reach P a b → P b c → Reach P a c

variable {V L : Type}

def Closed (G P : V → V → Prop) : Prop :=
  ∀ a b, G a b → Reach P a b → P a b

def ClosedIn (S : L → V → V → Prop) (P : V → V → Prop) : Prop :=
  ∀ l, Closed (S l) (fun a b => P a b ∧ S l a b)

def Chain (P : V → V → Prop) (v : Nat → V) (m : Nat) : Prop :=
  ∀ i, i < m → P (v i) (v (i + 1))

/-- Only indices 0 through m matter. The case m = 2 is a triangle. -/
structure Induced (G : V → V → Prop) (v : Nat → V) (m : Nat) : Prop where
  length : 2 ≤ m
  inj : ∀ i j, i ≤ m → j ≤ m → v i = v j → i = j
  adj : ∀ i j, i < j → j ≤ m →
    (G (v i) (v j) ↔ j = i + 1 ∨ (i = 0 ∧ j = m))

def CycleOK (G : V → V → Prop) (S : L → V → V → Prop) : Prop :=
  ∀ (v : Nat → V) (m : Nat), Induced G v m →
    ∃ l, Chain (S l) v m ∧ S l (v 0) (v m)

variable {G P : V → V → Prop} {S : L → V → V → Prop}
         {a b c : V} {v : Nat → V} {m : Nat}

theorem Reach.trans (h : Reach P a b) (k : Reach P b c) : Reach P a c := by
  induction k with
  | refl => exact h
  | tail _ e ih => exact .tail ih e

theorem Reach.reverse (h : Reach P a b) (ps : ∀ {u w}, P u w → P w u) :
    Reach P b a := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact Reach.trans (.tail (.refl _) (ps e)) ih

theorem Chain.reach (h : Chain P v m) : Reach P (v 0) (v m) := by
  induction m with
  | zero => exact .refl _
  | succ n ih =>
    exact .tail (ih (fun i hi => h i (by omega))) (h n (by omega))

theorem Reach.chain (h : Reach P a b) :
    ∃ (m : Nat) (v : Nat → V), v 0 = a ∧ v m = b ∧ Chain P v m := by
  induction h with
  | refl =>
    exact ⟨0, fun _ => a, rfl, rfl, fun i hi => by omega⟩
  | @tail b c _ e ih =>
    obtain ⟨n, f, h0, hn, hf⟩ := ih
    refine ⟨n + 1, fun i => if i ≤ n then f i else c, ?_, ?_, ?_⟩
    · simpa using h0
    · simp [show ¬ n + 1 ≤ n by omega]
    · intro i hi
      by_cases hl : i < n
      · simpa only [show i ≤ n by omega, show i + 1 ≤ n by omega,
          ↓reduceIte] using hf i hl
      · have he : i = n := by omega
        subst i
        simpa [hn, show ¬ n + 1 ≤ n by omega] using e

/-! ## Sufficiency

Strong induction on path length minimizes over every possible pair of
endpoints at once. A marked shortcut contracts the chain. Any remaining
proper chord bounds a shorter chain to which induction applies.
-/

private theorem shorten (h : Chain P v m) {i j : Nat}
    (gap : i + 1 < j) (bound : j ≤ m) (edge : P (v i) (v j)) :
    ∃ (n : Nat) (w : Nat → V), n < m ∧ w 0 = v 0 ∧ w n = v m ∧ Chain P w n := by
  let d := j - (i + 1)
  let n := m - d
  let w := fun t => if t ≤ i then v t else v (t + d)
  refine ⟨n, w, by omega, ?_, ?_, ?_⟩
  · simp [w]
  · simp only [w, show ¬ n ≤ i by omega, ↓reduceIte, show n + d = m by omega]
  · intro t ht
    by_cases lt : t < i
    · simp only [w, show t ≤ i by omega, show t + 1 ≤ i by omega, ↓reduceIte]
      exact h t (by omega)
    · by_cases eq : t = i
      · subst t
        simp only [w, Nat.le_refl i, show ¬ i + 1 ≤ i by omega, ↓reduceIte,
          show i + 1 + d = j by omega]
        exact edge
      · simp only [w, show ¬ t ≤ i by omega, show ¬ t + 1 ≤ i by omega, ↓reduceIte,
          show t + 1 + d = t + d + 1 by omega]
        exact h (t + d) (by omega)

private theorem distinct_of_no_shortcut (h : Chain P v m)
    (diff : v 0 ≠ v m)
    (no : ∀ i j, i + 1 < j → j ≤ m → ¬ P (v i) (v j))
    (i j : Nat) (lt : i < j) (bound : j ≤ m) (eq : v i = v j) : False := by
  by_cases small : j < m
  · apply no i (j + 1) (by omega) (by omega)
    rw [eq]
    exact h j small
  · have e : j = m := by omega
    subst j
    by_cases z : i = 0
    · subst i
      exact diff eq
    · apply no (i - 1) m (by omega) (by omega)
      rw [← eq]
      simpa only [show i - 1 + 1 = i by omega] using h (i - 1) (by omega)

theorem closed_of_cycle (gi : ∀ a, ¬ G a a) (pg : ∀ {a b}, P a b → G a b)
    (cov : CycleOK G S) (hc : ClosedIn S P) : Closed G P := by
  intro a b edge path
  obtain ⟨n, f, rfl, rfl, hf⟩ := path.chain
  clear path
  induction n using Nat.strongRecOn generalizing f with
  | ind n ih =>
    have diff : f 0 ≠ f n := by
      intro eq
      exact gi (f n) (eq ▸ edge)
    by_cases short : n < 2
    · have e : n = 1 := by
        have nz : n ≠ 0 := by intro eq; subst n; exact diff rfl
        omega
      subst n
      exact hf 0 (by omega)
    by_cases goal : P (f 0) (f n)
    · exact goal
    have no : ∀ i j, i + 1 < j → j ≤ n → ¬ P (f i) (f j) := by
      intro i j gap bound marked
      obtain ⟨k, w, less, e0, ek, hw⟩ := shorten hf gap bound marked
      have h := ih k less w hw (by rw [e0, ek]; exact edge)
      rw [e0, ek] at h
      exact goal h
    have ci : Induced G f n := by
      refine ⟨by omega, ?_, ?_⟩
      · intro i j hi hj eq
        by_cases ij : i < j
        · exact False.elim (distinct_of_no_shortcut hf diff no i j ij hj eq)
        by_cases ji : j < i
        · exact False.elim (distinct_of_no_shortcut hf diff no j i ji hi eq.symm)
        omega
      · intro i j lt bound
        constructor
        · intro chord
          by_cases near : j = i + 1
          · exact .inl near
          by_cases ends : i = 0 ∧ j = n
          · exact .inr ends
          have sub : Chain P (fun t => f (i + t)) (j - i) := by
            intro t ht
            exact hf (i + t) (by omega)
          have h := ih (j - i) (by omega) (fun t => f (i + t)) sub
            (by simpa only [Nat.add_zero, show i + (j - i) = j by omega] using chord)
          exact False.elim (no i j (by omega) bound
            (by simpa only [Nat.add_zero, show i + (j - i) = j by omega] using h))
        · intro choice
          cases choice with
          | inl e =>
            subst j
            exact pg (hf i (by omega))
          | inr e =>
            rw [e.1, e.2]
            exact edge
    obtain ⟨l, along, last⟩ := cov f n ci
    have both : Chain (fun a b => P a b ∧ S l a b) f n :=
      fun i hi => ⟨hf i hi, along i hi⟩
    exact (hc l _ _ last both.reach).1

/-! ## Necessity

Remove the closing edge of an uncovered induced cycle. The remaining
undirected chain is closed in every slice. Backtracking inside a slice
cannot bypass a missing edge, by the prefix invariant below.
-/

def Spine (v : Nat → V) (m : Nat) (a b : V) : Prop :=
  ∃ i, i < m ∧ ((a = v i ∧ b = v (i + 1)) ∨ (a = v (i + 1) ∧ b = v i))

theorem Spine.symm (h : Spine v m a b) : Spine v m b a := by
  obtain ⟨i, hi, o⟩ := h
  exact ⟨i, hi, o.elim (fun e => .inr e.symm) (fun e => .inl e.symm)⟩

theorem Spine.sub (gs : ∀ {a b}, G a b → G b a) (ci : Induced G v m)
    (h : Spine v m a b) : G a b := by
  obtain ⟨i, hi, o⟩ := h
  have e := (ci.adj i (i + 1) (by omega) hi).mpr (.inl rfl)
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact e
  · exact gs e

theorem Spine.chain (v : Nat → V) (m : Nat) : Chain (Spine v m) v m :=
  fun i hi => ⟨i, hi, .inl ⟨rfl, rfl⟩⟩

theorem Induced.not_spine (ci : Induced G v m) : ¬ Spine v m (v 0) (v m) := by
  rintro ⟨i, hi, e⟩
  have len := ci.length
  cases e with
  | inl h =>
    have h₁ := ci.inj 0 i (by omega) (by omega) h.1
    have h₂ := ci.inj m (i + 1) (by omega) (by omega) h.2
    omega
  | inr h =>
    have h₁ := ci.inj 0 (i + 1) (by omega) (by omega) h.1
    omega

private theorem spine_prefix (ci : Induced G v m)
    (path : Reach (fun x y => Spine v m x y ∧ P x y) (v 0) b) :
    ∃ i, i ≤ m ∧ b = v i ∧ Chain P v i := by
  induction path with
  | refl => exact ⟨0, Nat.zero_le _, rfl, fun j hj => by omega⟩
  | tail _ step ih =>
    obtain ⟨i, hi, h, prefixEdges⟩ := ih
    obtain ⟨⟨j, hj, o⟩, edge⟩ := step
    cases o with
    | inl e =>
      have ij := ci.inj i j hi (by omega) (h.symm.trans e.1)
      subst i
      refine ⟨j + 1, hj, e.2, ?_⟩
      intro k hk
      by_cases lt : k < j
      · exact prefixEdges k lt
      have eq : k = j := by omega
      rw [eq, ← e.1, ← e.2]
      exact edge
    | inr e =>
      have ij := ci.inj i (j + 1) hi hj (h.symm.trans e.1)
      exact ⟨j, by omega, e.2, fun k hk => prefixEdges k (by omega)⟩

private theorem spine_index (diff : a ≠ b)
    (path : Reach (fun x y => Spine v m x y ∧ P x y) a b) :
    ∃ i, i ≤ m ∧ b = v i := by
  cases path with
  | refl => exact False.elim (diff rfl)
  | tail _ e =>
    obtain ⟨i, hi, o⟩ := e.1
    cases o with
    | inl h => exact ⟨i + 1, hi, h.2⟩
    | inr h => exact ⟨i, by omega, h.2⟩

theorem spine_closedIn (gi : ∀ a, ¬ G a a)
    (ss : ∀ l, ∀ {a b}, S l a b → S l b a)
    (sg : ∀ l, ∀ {a b}, S l a b → G a b)
    (ci : Induced G v m)
    (bad : ¬ ∃ l, Chain (S l) v m ∧ S l (v 0) (v m)) : ClosedIn S (Spine v m) := by
  intro l a b edge path
  have diff : a ≠ b := by
    intro e
    subst b
    exact gi a (sg l edge)
  have rev := path.reverse (fun h => ⟨h.1.symm, ss l h.2⟩)
  obtain ⟨j, hj, rfl⟩ := spine_index diff path
  obtain ⟨i, hi, rfl⟩ := spine_index diff.symm rev
  have ordered : ∀ p q, p < q → q ≤ m → S l (v p) (v q) →
      Reach (fun x y => Spine v m x y ∧ S l x y) (v p) (v q) →
      Spine v m (v p) (v q) := by
    intro p q lt bound e h
    cases (ci.adj p q lt bound).mp (sg l e) with
    | inl ne =>
      subst q
      exact Spine.chain v m p bound
    | inr en =>
      obtain ⟨rfl, rfl⟩ := en
      obtain ⟨k, hk, eq, pre⟩ := spine_prefix ci h
      have same := ci.inj _ k (Nat.le_refl _) hk eq
      subst k
      exact False.elim (bad ⟨l, pre, e⟩)
  refine ⟨?_, edge⟩
  by_cases lt : i < j
  · exact ordered i j lt hj edge path
  · have ne : i ≠ j := fun e => diff (congrArg v e)
    exact (ordered j i (by omega) hi (ss l edge) rev).symm

/-- Universal closure of marked edges is equivalent to the induced-cycle
criterion. The reverse implication has an explicit witness, Spine. -/
theorem cycle_iff_closed (G : V → V → Prop) (S : L → V → V → Prop)
    (gs : ∀ {a b}, G a b → G b a) (gi : ∀ a, ¬ G a a)
    (ss : ∀ l, ∀ {a b}, S l a b → S l b a)
    (sg : ∀ l, ∀ {a b}, S l a b → G a b) :
    CycleOK G S ↔ ∀ P : V → V → Prop, (∀ {a b}, P a b → P b a) →
      (∀ {a b}, P a b → G a b) → ClosedIn S P → Closed G P := by
  constructor
  · intro cov P _ pg hc
    exact closed_of_cycle gi pg cov hc
  · intro h v m ci
    apply Classical.byContradiction
    intro bad
    have hc := h (Spine v m) (fun e => e.symm) (fun e => Spine.sub gs ci e)
      (spine_closedIn gi ss sg ci bad)
    have len := ci.length
    have e := (ci.adj 0 m (by omega) (Nat.le_refl _)).mpr (.inr ⟨rfl, rfl⟩)
    exact ci.not_spine (hc _ _ e (Spine.chain v m).reach)

end UF

