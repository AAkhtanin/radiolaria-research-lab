/-
Six rows, one edit outside I and J. Lean core only.
                       a     b     c     d     e     f
Before (k,x,y,z)     0000  0010  0111  1000  1011  1111
After                0000  0010  0111  1000  1010  1111
-/
namespace HiddenBit

inductive Row where | a | b | c | d | e | f
open Row
def k : Row → Nat | a | b | c => 0 | d | e | f => 1
def x : Row → Nat | a | b | d | e => 0 | c | f => 1
def y : Row → Nat | a | d => 0 | b | c | e | f => 1
def z (after : Bool) : Row → Nat
  | a | b | d => 0
  | c | f => 1
  | e => match after with | false => 1 | true => 0

-- By construction the visible relations never depend on 'after'.
abbrev Rel := Row → Row → Prop
def K : Rel := fun u v => k u = k v
def I : Rel := fun u v => K u v ∧ x u = x v
def J : Rel := fun u v => K u v ∧ y u = y v
def Same (P Q : Rel) := ∀ u v, P u v ↔ Q u v
inductive Join (R S : Rel) : Rel where
  | l {u v} : R u v → Join R S u v
  | r {u v} : S u v → Join R S u v
  | refl (u) : Join R S u u
  | symm {u v} : Join R S u v → Join R S v u
  | trans {u v w} : Join R S u v → Join R S v w → Join R S u w

def NI (t : Bool) (R : Rel) : Rel := fun u v => Join R I u v ∧ y u = y v ∧ z t u = z t v
def NJ (t : Bool) (R : Rel) : Rel := fun u v => Join R J u v ∧ x u = x v ∧ z t u = z t v
def NK (t : Bool) (R : Rel) : Rel := fun u v =>
  Join R K u v ∧ x u = x v ∧ y u = y v ∧ z t u = z t v
def transfer (t : Bool) := ∀ R : Rel, Equivalence R →
  Same (NI t R) R → Same (NJ t R) R → Same (NK t R) R

private theorem lift {R S T : Rel} (eqv : Equivalence T)
    (p : ∀ u v, R u v → T u v) (q : ∀ u v, S u v → T u v)
    {u v} (j : Join R S u v) : T u v := by
  induction j with
  | l h => exact p _ _ h
  | r h => exact q _ _ h
  | refl => exact eqv.refl _
  | symm _ ih => exact eqv.symm ih
  | trans _ _ ih jh => exact eqv.trans ih jh

def mid (u : Row) := match k u with | 0 => b | _ => e

theorem positive : Same (Join I J) K := by
  have step (u : Row) : Join I J u (mid u) := by
    cases u
    all_goals first | exact .l ⟨rfl,rfl⟩ | exact .r ⟨rfl,rfl⟩
  intro u v
  constructor
  · exact @lift I J K ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      (fun _ _ p => p.1) (fun _ _ p => p.1) u v
  · intro p
    have t := step u
    change k u = k v at p
    unfold mid at t
    rw [p] at t
    exact t.trans (step v).symm

-- Before: label identifies just a and d. The other two labels bound the joins.
def label : Row → Nat | a | d => 0 | b => 1 | c => 2 | e => 3 | f => 4
def ci : Row → Nat | a | b | d | e => 0 | c => 1 | f => 2
def cj : Row → Nat | a | d => 0 | b | c => 1 | e | f => 2
def ker (m : Row → Nat) : Rel := fun u v => m u = m v
theorem kerEq (m) : Equivalence (ker m) := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

private theorem table (u v : Row) :
    (label u = label v → ci u = ci v ∧ cj u = cj v ∧ x u = x v ∧ y u = y v ∧ z false u = z false v) ∧
    (k u = k v ∧ x u = x v → ci u = ci v) ∧ (k u = k v ∧ y u = y v → cj u = cj v) ∧
    (ci u = ci v ∧ y u = y v ∧ z false u = z false v → label u = label v) ∧
    (cj u = cj v ∧ x u = x v ∧ z false u = z false v → label u = label v) := by
  cases u <;> cases v <;> decide

theorem before : ¬ transfer false := by
  have ri : Same (NI false (ker label)) (ker label) := by
    intro u v
    have inv := @lift (ker label) I (ker ci) (kerEq ci)
      (fun i j p => ((table i j).1 p).1) (fun i j => (table i j).2.1) u v
    exact ⟨fun p => (table u v).2.2.2.1 ⟨inv p.1,p.2⟩,
           fun p => ⟨.l p, ((table u v).1 p).2.2.2⟩⟩
  have rj : Same (NJ false (ker label)) (ker label) := by
    intro u v
    have inv := @lift (ker label) J (ker cj) (kerEq cj)
      (fun i j p => ((table i j).1 p).2.1) (fun i j => (table i j).2.2.1) u v
    exact ⟨fun p => (table u v).2.2.2.2 ⟨inv p.1,p.2⟩,
           fun p => ⟨.l p, ((table u v).1 p).2.2.1, ((table u v).1 p).2.2.2.2⟩⟩
  intro h
  have p : Join (ker label) K c a := .r rfl
  have q : Join (ker label) K a d := .l rfl
  have bad := (h _ (kerEq _) ri rj c f).mp ⟨p.trans (q.trans (.r rfl)), rfl,rfl,rfl⟩
  exact (by decide : label c ≠ label f) bad

-- After: b and e have the same full context. Every row can reach its
-- middle row at fixed x or fixed y, with the choice determined by x.
private theorem via (u v : Row) :
    x u = x v → (I u (mid u) ∧ I v (mid v)) ∨ (J u (mid u) ∧ J v (mid v)) := by
  unfold I J K
  cases u <;> cases v <;> decide

theorem after : transfer true := by
  intro R eqv ri rj
  have ctxt (u v : Row) : x (mid u) = x (mid v) ∧ y (mid u) = y (mid v) ∧
      z true (mid u) = z true (mid v) := by cases u <;> cases v <;> decide
  have image (u v : Row) (p : R u v) : R (mid u) (mid v) := by
    obtain ⟨hx,hy,hz⟩ := ctxt u v
    rcases via u v ((rj u v).mpr p).2.1 with ⟨s,t⟩ | ⟨s,t⟩
    · exact (ri _ _).mp ⟨.trans (.symm (.r s)) (.trans (.l p) (.r t)), hy,hz⟩
    · exact (rj _ _).mp ⟨.trans (.symm (.r s)) (.trans (.l p) (.r t)), hx,hz⟩
  have sameKey (u v : Row) (p : K u v) : R (mid u) (mid v) := by
    change k u = k v at p
    unfold mid
    rw [p]
    exact eqv.refl _
  intro u v
  constructor
  · rintro ⟨walk,hx,hy,hz⟩
    have t : R (mid u) (mid v) := @lift R K (fun i j => R (mid i) (mid j))
      ⟨fun _ => eqv.refl _, fun p => eqv.symm p, fun p q => eqv.trans p q⟩ image sameKey u v walk
    rcases via u v hx with ⟨s,w⟩ | ⟨s,w⟩
    · exact (ri _ _).mp ⟨.trans (.r s) (.trans (.l t) (.symm (.r w))), hy,hz⟩
    · exact (rj _ _).mp ⟨.trans (.r s) (.trans (.l t) (.symm (.r w))), hx,hz⟩
  · exact fun p => ⟨.l p, ((rj u v).mpr p).2.1, ((ri u v).mpr p).2⟩

theorem hidden_bit (t : Bool) : Same (Join I J) K ∧ (transfer t ↔ t = true) := by
  refine ⟨positive, ?_⟩
  cases t with
  | false => exact ⟨fun h => False.elim (before h), fun h => by cases h⟩
  | true => exact ⟨fun _ => rfl, fun _ => after⟩

#print axioms positive
#print axioms before
#print axioms after
#print axioms hidden_bit
end HiddenBit
