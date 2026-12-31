/-
  A one-bit change to a finite domain. Uses Lean core only.
  I = {k,x}, J = {k,y}, K = {k}. The row names are stable indices.
  before: a=000, b=010, c=012, d=100, e=101, f=201, g=202, h=212
  after:  c=002, with all other rows unchanged.
-/
namespace OneBit

inductive Row where
  | a | b | c | d | e | f | g | h
  deriving DecidableEq
open Row

def k : Row → Nat
  | a | b | c => 0
  | d | e => 1
  | f | g | h => 2

def x (after : Bool) : Row → Nat
  | b | h => 1
  | c => match after with | true => 0 | false => 1
  | a | d | e | f | g => 0

def y : Row → Nat
  | a | b | d => 0
  | e | f => 1
  | c | g | h => 2

abbrev Rel := Row → Row → Prop
def I (after : Bool) : Rel := fun u v => k u = k v ∧ x after u = x after v
def J : Rel := fun u v => k u = k v ∧ y u = y v
def K : Rel := fun u v => k u = k v
def ctx (after : Bool) : Rel := fun u v => x after u = x after v ∧ y u = y v

-- Least equivalence relation containing both inputs.
inductive Join (R S : Rel) : Rel where
  | left {u v} : R u v → Join R S u v
  | right {u v} : S u v → Join R S u v
  | refl (u) : Join R S u u
  | symm {u v} : Join R S u v → Join R S v u
  | trans {u v w} : Join R S u v → Join R S v w → Join R S u w

def NI (after : Bool) (R : Rel) : Rel := fun u v => Join R (I after) u v ∧ y u = y v
def NJ (after : Bool) (R : Rel) : Rel := fun u v => Join R J u v ∧ x after u = x after v
def NK (after : Bool) (R : Rel) : Rel := fun u v => Join R K u v ∧ ctx after u v
def Same (P Q : Rel) := ∀ u v, P u v ↔ Q u v

-- Witness R with the two nonsingleton blocks {a,d} and {e,f}.
def label : Row → Nat
  | a | d => 0
  | e | f => 1
  | b => 2
  | c => 3
  | g => 4
  | h => 5

def witness : Rel := fun u v => label u = label v
theorem witness_equivalence : Equivalence witness :=
  ⟨fun _ => rfl, fun p => Eq.symm p, fun p q => Eq.trans p q⟩

-- Component labels are upper bounds on reachability in the two joins.
def ci : Row → Nat
  | a | d | e | f | g => 0
  | b | c => 1
  | h => 2

def cj : Row → Nat
  | a | b | d => 0
  | e | f => 1
  | g | h => 2
  | c => 3

theorem invariant {R S : Rel} (q : Row → Nat)
    (r : ∀ u v, R u v → q u = q v) (s : ∀ u v, S u v → q u = q v)
    {u v : Row} (p : Join R S u v) : q u = q v := by
  induction p with
  | left h => exact r _ _ h
  | right h => exact s _ _ h
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

private theorem tableI (u v : Row) :
    (label u = label v → ci u = ci v ∧ y u = y v) ∧
    (k u = k v ∧ x false u = x false v → ci u = ci v) ∧
    (ci u = ci v ∧ y u = y v → label u = label v) := by
  cases u <;> cases v <;> decide

private theorem tableJ (u v : Row) :
    (label u = label v → cj u = cj v ∧ x false u = x false v) ∧
    (k u = k v ∧ y u = y v → cj u = cj v) ∧
    (cj u = cj v ∧ x false u = x false v → label u = label v) := by
  cases u <;> cases v <;> decide

theorem before_I : Same (NI false witness) witness := by
  intro u v
  have inv := @invariant witness (I false) ci
    (fun u₀ v₀ p => ((tableI u₀ v₀).1 p).1) (fun u₀ v₀ => (tableI u₀ v₀).2.1)
  exact ⟨fun p => (tableI u v).2.2 ⟨inv p.1,p.2⟩,
         fun p => ⟨.left p, ((tableI u v).1 p).2⟩⟩

theorem before_J : Same (NJ false witness) witness := by
  intro u v
  have inv := @invariant witness J cj
    (fun u₀ v₀ p => ((tableJ u₀ v₀).1 p).1) (fun u₀ v₀ => (tableJ u₀ v₀).2.1)
  exact ⟨fun p => (tableJ u v).2.2 ⟨inv p.1,p.2⟩,
         fun p => ⟨.left p, ((tableJ u v).1 p).2⟩⟩

theorem before_K : NK false witness c h ∧ ¬ witness c h := by
  have p : Join witness K c a := .right rfl
  have q : Join witness K a d := .left rfl
  have r : Join witness K d e := .right rfl
  have s : Join witness K e f := .left rfl
  have t : Join witness K f h := .right rfl
  exact ⟨⟨.trans p (.trans q (.trans r (.trans s t))),rfl,rfl⟩, by unfold witness; decide⟩

theorem after_I : NI true witness c g ∧ ¬ witness c g := by
  have p : Join witness (I true) c a := .right ⟨rfl,rfl⟩
  have q : Join witness (I true) a d := .left rfl
  have r : Join witness (I true) d e := .right ⟨rfl,rfl⟩
  have s : Join witness (I true) e f := .left rfl
  have t : Join witness (I true) f g := .right ⟨rfl,rfl⟩
  exact ⟨⟨.trans p (.trans q (.trans r (.trans s t))),rfl⟩, by unfold witness; decide⟩

-- After changing c, every distinct pair sharing its context lies at x=0.
-- Retract b and h to x=0 without changing the key.
def project : Row → Row
  | b => a
  | h => g
  | a => a
  | c => c
  | d => d
  | e => e
  | f => f
  | g => g

private theorem projectKey (u : Row) :
    k (project u) = k u ∧ x true (project u) = 0 := by
  cases u <;> decide

private theorem projectPair (u v : Row) :
    x true u = x true v ∧ y u = y v →
      u = v ∨ (project u = u ∧ project v = v) := by
  cases u <;> cases v <;> decide

private theorem liftWalk {R : Rel}
    (inCtx : ∀ u v, R u v → ctx true u v)
    {u v : Row} (p : Join R K u v) :
    Join R (I true) (project u) (project v) := by
  induction p with
  | @left u₀ v₀ h =>
    rcases projectPair u₀ v₀ (inCtx u₀ v₀ h) with same | ⟨pa,pb⟩
    · rw [same]; exact .refl _
    · rw [pa,pb]; exact .left h
  | @right u₀ v₀ h =>
    exact .right ⟨(projectKey u₀).1.trans (Eq.trans h (projectKey v₀).1.symm),
                  (projectKey u₀).2.trans (projectKey v₀).2.symm⟩
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih jh => exact .trans ih jh

-- Universal implication on the second eight-row domain.
theorem after_transfer (R : Rel) (eqv : Equivalence R)
    (ri : Same (NI true R) R) (rj : Same (NJ true R) R) :
    Same (NK true R) R := by
  have inCtx : ∀ u v, R u v → ctx true u v :=
    fun u v p => ⟨((rj u v).mpr p).2, ((ri u v).mpr p).2⟩
  intro u v
  constructor
  · intro p
    rcases projectPair u v p.2 with same | ⟨pu,pv⟩
    · rw [same]; exact eqv.refl _
    · have z := liftWalk inCtx p.1
      rw [pu,pv] at z
      exact (ri u v).mp ⟨z,p.2.2⟩
  · exact fun p => ⟨.left p, inCtx u v p⟩

-- For either domain the positive join identity follows from paths
-- within each fibre. Choose one representative for each key.
def rep (n : Nat) : Row :=
  match n with
  | 0 => a
  | 1 => d
  | _ => g

private theorem toRep (after : Bool) (u : Row) :
    Join (I after) J u (rep (k u)) := by
  cases u with
  | a => exact .refl _
  | b => exact .right ⟨rfl,rfl⟩
  | c =>
    cases after with
    | false =>
      have s : Join (I false) J c b := .left ⟨rfl,rfl⟩
      exact s.trans (.right ⟨rfl,rfl⟩)
    | true => exact .left ⟨rfl,rfl⟩
  | d => exact .refl _
  | e => exact .left ⟨rfl,rfl⟩
  | f => exact .left ⟨rfl,rfl⟩
  | g => exact .refl _
  | h => exact .right ⟨rfl,rfl⟩

theorem positive (after : Bool) : Same (Join (I after) J) K := by
  intro u v
  constructor
  · exact @invariant (I after) J k (fun _ _ p => p.1) (fun _ _ p => p.1) u v
  · intro h
    have left := toRep after u
    change k u = k v at h
    rw [h] at left
    exact left.trans (toRep after v).symm

-- Together, one positive identity on both domains and an exact
-- classification of the nonpositive transfer on this pair of domains.
def transfer (after : Bool) : Prop :=
  ∀ R : Rel, Equivalence R → Same (NI after R) R → Same (NJ after R) R →
    Same (NK after R) R

theorem one_bit (after : Bool) :
    Same (Join (I after) J) K ∧ (transfer after ↔ after = true) := by
  refine ⟨positive after, ?_⟩
  cases after with
  | false =>
    constructor
    · intro t
      have bad := t witness witness_equivalence before_I before_J
      exact False.elim (before_K.2 ((bad c h).mp before_K.1))
    · intro impossible
      cases impossible
  | true => exact ⟨fun _ => rfl, fun _ => after_transfer⟩

#print axioms one_bit
#print axioms positive
#print axioms witness_equivalence
#print axioms before_I
#print axioms before_J
#print axioms before_K
#print axioms after_I
#print axioms after_transfer
end OneBit
