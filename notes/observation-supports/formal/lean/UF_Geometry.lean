import UF_Cycle
import UF_Model

namespace UF
variable {F D V T K C : Type}

-- Full coordinates on a selected set. The unused keys have no incident edges.
abbrev Coords (A : View F) (V : Type) := {i : F // A i} → V
abbrev Key (I J : View F) (V : Type) := Coords (Meet I J) V
abbrev Ctx (I J : View F) (V : Type) := Coords (Outside (Meet I J)) V

def key (d : Table F D V) (I J : View F) (r : D) : Key I J V :=
  fun i => d.cell r i.val
def ctx (d : Table F D V) (I J : View F) (r : D) : Ctx I J V :=
  fun i => d.cell r i.val

theorem row_unique {d : Table F D V} {I J : View F} {r s : D}
    (h : key d I J r = key d I J s) (g : ctx d I J r = ctx d I J s) : r = s := by
  apply d.separate
  intro i
  by_cases m : Meet I J i
  · exact congrFun h ⟨i,m⟩
  · exact congrFun g ⟨i,m⟩

def Axis (I J L : View F) : Bin (Ctx I J V) :=
  fun c e => ∀ i, L i.val → c i = e i

theorem axisLaw (I J L : View F) : Law (Axis (V := V) I J L) :=
  ⟨fun _ _ _ => rfl, fun _ _ h i hi => (h i hi).symm,
   fun _ _ _ h g i hi => (h i hi).trans (g i hi)⟩

-- X and Y are equalities of *blocks*. No binary or single-coordinate assumption.
structure Layout (K C : Type) where
  has : K → C → Prop
  X : Bin C
  Y : Bin C
  lx : Law X
  ly : Law Y

def layout (d : Table F D V) (I J : View F) : Layout (Key I J V) (Ctx I J V) where
  has k c := ∃ r, key d I J r = k ∧ ctx d I J r = c
  X := Axis I J I
  Y := Axis I J J
  lx := axisLaw I J I
  ly := axisLaw I J J

namespace Layout
variable (g : Layout K C)
def Share (a b : K) (c : C) : Prop := g.has a c ∧ g.has b c
def Edge : Bin K := fun a b => a ≠ b ∧ ∃ c, g.Share a b c

-- A tag is a side plus a representative context. Only that side is compared.
def side (l : Sum C C) (d : C) : Prop :=
  match l with
  | .inl c => g.X c d
  | .inr c => g.Y c d
def Slice (l : Sum C C) : Bin K :=
  fun a b => a ≠ b ∧ ∃ d, g.Share a b d ∧ g.side l d

def Inside (a b : K) : Bin C :=
  fun c e => g.Share a b c ∧ g.Share a b e ∧ (g.X c e ∨ g.Y c e)
def Overlaps : Prop :=
  ∀ a b, a ≠ b → ∀ c e, g.Share a b c → g.Share a b e → Reach (g.Inside a b) c e
def Cycles : Prop := CycleOK g.Edge g.Slice

-- Context-sensitive marks. A marked *edge* need not yet be marked everywhere.
def Strict (M : K → K → C → Prop) : Prop :=
  ∀ a b c, M a b c → a ≠ b ∧ g.Share a b c ∧ M b a c
def Sat (B : Bin C) (M : K → K → C → Prop) : Prop :=
  ∀ a b c, a ≠ b → g.Share a b c →
    Reach (fun i j => ∃ e, B c e ∧ M i j e) a b → M a b c
def MarkTransfer : Prop :=
  ∀ M, g.Strict M → g.Sat g.X M → g.Sat g.Y M → g.Sat AllRel M

end Layout

-- On rows, equality on either view keeps the key fixed and allows z to move.
def C1 (d : Table F D V) (I J : View F) : Prop :=
  ∀ r s, Agree d (Meet I J) r s →
    Reach (fun u v => Agree d I u v ∨ Agree d J u v) r s
def C2 (d : Table F D V) (I J : View F) : Prop := (layout d I J).Overlaps
def C3 (d : Table F D V) (I J : View F) : Prop := (layout d I J).Cycles
def Good (d : Table F D V) (I J : View F) : Prop := C1 d I J ∧ C2 d I J ∧ C3 d I J
def Tests (d : Table F D V) : Prop :=
  ∀ (W : View F) (a b : F), ¬ W a → ¬ W b → a ≠ b →
    Good d (AddOne W a) (AddOne W b)

theorem positive_iff (d : Table F D V) (I J : View F) : Positive d I J ↔ C1 d I J := by
  let P : Bin D := fun u v => Agree d I u v ∨ Agree d J u v
  have sym : ∀ {a b}, P a b → P b a :=
    fun {a b} h => Or.imp ((agreeLaw d I).2.1 a b) ((agreeLaw d J).2.1 a b) h
  have law : Law (Reach P) :=
    ⟨Reach.refl, fun _ _ h => h.reverse sym, fun _ _ _ h k => h.trans k⟩
  constructor
  · intro pos
    exact pos (Reach P) law (fun r _ h => .tail (.refl r) (.inl h))
      (fun r _ h => .tail (.refl r) (.inr h))
  · intro h R hr hi hj r s eq
    have go : ∀ u v, Reach P u v → R u v := by
      intro u v p
      induction p with
      | refl => exact hr.1 _
      | tail _ e ih => exact hr.2.2 _ _ _ ih (Or.elim e (hi _ _) (hj _ _))
    exact go r s (h r s eq)

-- Two outstanding interfaces. Neither definition asserts the existence of a proof.
def RowBridge (d : Table F D V) (I J : View F) : Prop :=
  Negative d I J ↔ (layout d I J).MarkTransfer
def MarkBridge (g : Layout K C) : Prop :=
  g.MarkTransfer ↔ g.Overlaps ∧ g.Cycles

theorem neg_from_bridges (d : Table F D V) (I J : View F)
    (rows : RowBridge d I J) (marks : MarkBridge (layout d I J)) :
    Negative d I J ↔ C2 d I J ∧ C3 d I J :=
  Iff.trans rows marks

theorem pair_from_neg (d : Table F D V) (c : Clock T) (I J : View F)
    (neg : Negative d I J ↔ C2 d I J ∧ C3 d I J) :
    Transfer d c I J ↔ Good d I J :=
  (transfer_split d c I J).trans (and_congr (positive_iff d I J) neg)

theorem global_from_pairs (d : Table F D V) (c : Clock T)
    (pairs : ∀ I J, Transfer d c I J ↔ Good d I J) :
    EveryLeast d c ↔ Tests d := by
  rw [least_transfer]
  exact ⟨fun h W a b na nb ne => (pairs _ _).mp (h W a b na nb ne),
         fun h W a b na nb ne => (pairs _ _).mpr (h W a b na nb ne)⟩

end UF
