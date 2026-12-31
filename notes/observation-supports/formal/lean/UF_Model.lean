import UF_Family
import UF_Time

namespace UF
variable {F D V T : Type}

-- A finite relation. Repeated projections are allowed, duplicate full rows are not.
structure Table (F D V : Type) where
  cell : D → F → V
  fields : Covered F
  rows : Covered D
  present : Nonempty D
  separate : ∀ r s, (∀ i, cell r i = cell s i) → r = s

abbrev View (F : Type) := F → Prop
abbrev Bin (D : Type) := D → D → Prop

def Outside (I : View F) : View F := fun i => ¬ I i
def Meet (I J : View F) : View F := fun i => I i ∧ J i

def Agree (d : Table F D V) (I : View F) : Bin D :=
  fun r s => ∀ i, I i → d.cell r i = d.cell s i

-- The join in the equivalence lattice, with its full induction principle.
inductive Join (R S : Bin D) : Bin D where
  | left {r s} : R r s → Join R S r s
  | right {r s} : S r s → Join R S r s
  | refl (r) : Join R S r r
  | symm {r s} : Join R S r s → Join R S s r
  | trans {r s t} : Join R S r s → Join R S s t → Join R S r t

def N (d : Table F D V) (L : View F) (R : Bin D) : Bin D :=
  fun r s => Join R (Agree d L) r s ∧ Agree d (Outside L) r s

def Pos (d : Table F D V) (L : View F) (R : Bin D) : Prop :=
  ∀ r s, Agree d L r s → R r s

def FixN (d : Table F D V) (L : View F) (R : Bin D) : Prop :=
  ∀ r s, N d L R r s ↔ R r s

def Supports (d : Table F D V) (c : Clock T) (p : T → Bin D) (L : View F) : Prop :=
  Holds c (Pos d L) (FixN d L) p

def Transfer (d : Table F D V) (c : Clock T) (I J : View F) : Prop :=
  ∀ p : T → Bin D, Admissible c p → Supports d c p I → Supports d c p J →
    Supports d c p (Meet I J)

def Positive (d : Table F D V) (I J : View F) : Prop :=
  ∀ R : Bin D, Law R → Pos d I R → Pos d J R → Pos d (Meet I J) R

def Negative (d : Table F D V) (I J : View F) : Prop :=
  ∀ R : Bin D, Law R → FixN d I R → FixN d J R → FixN d (Meet I J) R

def EveryLeast (d : Table F D V) (c : Clock T) : Prop :=
  ∀ p : T → Bin D, Admissible c p → HasLeast (Supports d c p)

theorem joinLaw (R S : Bin D) : Law (Join R S) :=
  ⟨Join.refl, fun _ _ => Join.symm, fun _ _ _ => Join.trans⟩

theorem joinLift {R S Q : Bin D} (eqv : Law Q)
    (h : ∀ r s, R r s → Q r s) (k : ∀ r s, S r s → Q r s)
    {r s} (p : Join R S r s) : Q r s := by
  induction p with
  | left e => exact h _ _ e
  | right e => exact k _ _ e
  | refl a => exact eqv.1 a
  | symm _ ih => exact eqv.2.1 _ _ ih
  | trans _ _ ih jh => exact eqv.2.2 _ _ _ ih jh

theorem agreeLaw (d : Table F D V) (I : View F) : Law (Agree d I) :=
  ⟨fun _ _ _ => rfl, fun _ _ p i h => (p i h).symm,
    fun _ _ _ p q i h => (p i h).trans (q i h)⟩

theorem fixDia (d : Table F D V) (L : View F) : FixN d L Dia := by
  intro r s
  constructor
  · rintro ⟨j,o⟩
    have h : Agree d L r s := joinLift (agreeLaw d L)
      (fun _ _ e i _ => congrArg (fun t => d.cell t i) e) (fun _ _ e => e) j
    apply d.separate
    intro i
    by_cases a : L i
    · exact h i a
    · exact o i a
  · intro h
    exact ⟨.left h, fun i _ => congrArg (fun t => d.cell t i) h⟩

theorem transfer_split (d : Table F D V) (c : Clock T) (I J : View F) :
    Transfer d c I J ↔ Positive d I J ∧ Negative d I J :=
  path_iff_pointwise c (Pos d I) (Pos d J) (Pos d (Meet I J))
    (FixN d I) (FixN d J) (FixN d (Meet I J))
    (fun _ _ _ => trivial) (fun _ _ _ => trivial) (fixDia d I) (fixDia d J)

theorem fixUp {d : Table F D V} {L M : View F} {R : Bin D}
    (inc : Sub L M) (fixL : FixN d L R) : FixN d M R := by
  have keep : ∀ r s, R r s → Agree d (Outside L) r s :=
    fun r s e => ((fixL r s).mpr e).2
  intro r s
  constructor
  · rintro ⟨j,o⟩
    apply (fixL r s).mp
    refine ⟨joinLift (joinLaw R (Agree d L)) (fun _ _ e => .left e)
      (fun _ _ e => .right (fun i h => e i (inc i h))) j, ?_⟩
    have a : Agree d (fun i => M i ∧ ¬ L i) r s :=
      joinLift (agreeLaw d (fun i => M i ∧ ¬ L i))
        (fun u v e i h => keep u v e i h.2) (fun _ _ e i h => e i h.1) j
    intro i hi
    by_cases m : M i
    · exact a i ⟨m,hi⟩
    · exact o i m
  · intro e
    exact ⟨.left e, fun i h => keep r s e i (fun l => h (inc i l))⟩

theorem supportsUp (d : Table F D V) (c : Clock T) (p : T → Bin D) :
    IsUp (Supports d c p) := by
  intro L M inc h t
  exact ⟨fun q r s e => (h t).1 q r s (fun i l => e i (inc i l)),
         fun q => fixUp inc ((h t).2 q)⟩

theorem fullSupport (d : Table F D V) (c : Clock T) (p : T → Bin D)
    (hp : Admissible c p) : Supports d c p (fun _ => True) := by
  intro t
  have law := hp.1 t
  have incl : ∀ r s, Agree d (fun _ => True) r s → p t r s := by
    intro r s h
    have e := d.separate r s (fun i => h i trivial)
    subst s
    exact law.1 r
  exact ⟨fun _ => incl, fun _ r s =>
    ⟨fun h => joinLift law (fun _ _ e => e) incl h.1,
     fun h => ⟨.left h, fun _ no => False.elim (no trivial)⟩⟩⟩

theorem least_transfer (d : Table F D V) (c : Clock T) :
    EveryLeast d c ↔ ∀ (W : View F) (a b : F), ¬ W a → ¬ W b → a ≠ b →
      Transfer d c (AddOne W a) (AddOne W b) := by
  constructor
  · intro h W a b _ _ _ p hp ha hb
    obtain ⟨L,ok,sub⟩ := h p hp
    exact supportsUp d c p _ _ (fun i hi => ⟨sub _ ha i hi, sub _ hb i hi⟩) ok
  · intro h p hp
    apply (least_iff_squares _ d.fields (supportsUp d c p) (fullSupport d c p hp)).mpr
    intro W a b na nb ne ha hb
    have t := h W a b na nb ne p hp ha hb
    apply supportsUp d c p _ W _ t
    intro i hi
    rcases hi.1 with wi | ia
    · exact wi
    rcases hi.2 with wi | ib
    · exact wi
    exact False.elim (ne (ia.symm.trans ib))

end UF
