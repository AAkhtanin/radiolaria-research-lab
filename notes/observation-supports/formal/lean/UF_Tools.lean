import UF_Geometry

namespace UF
variable {F D V K C : Type}

-- Non-vacuity of the clock assumptions, independent of a real-number library.
def intClock : Clock Int where
  le a b := a ≤ b
  total := by intros; omega
  antisymm := by intros; omega
  trans := by intros; omega
  refl := by intros; omega
  zero := 0
  past t := ⟨t-1, by omega⟩
  future t := ⟨t+1, by omega⟩

theorem reachMap {P Q : Bin K} (inc : ∀ a b, P a b → Q a b)
    {a b : K} (h : Reach P a b) : Reach Q a b := by
  induction h with
  | refl => exact .refl _
  | tail _ e ih => exact .tail ih (inc _ _ e)

namespace Layout
variable (g : Layout K C)

theorem cycle_rule :
    g.Cycles ↔ ∀ P : Bin K, (∀ {a b}, P a b → P b a) →
      (∀ {a b}, P a b → g.Edge a b) → ClosedIn g.Slice P → Closed g.Edge P := by
  apply cycle_iff_closed
  · rintro a b ⟨n,c,h,k⟩
    exact ⟨Ne.symm n,c,k,h⟩
  · exact fun a e => e.1 rfl
  · rintro l a b ⟨n,c,⟨h,k⟩,s⟩
    exact ⟨Ne.symm n,c,⟨k,h⟩,s⟩
  · rintro _ _ _ ⟨n,c,h,_⟩
    exact ⟨n,c,h⟩

-- Propagate a single observed mark through the entire overlap.
theorem uniform {M : K → K → C → Prop} (conn : g.Overlaps)
    (st : g.Strict M) (sx : g.Sat g.X M) (sy : g.Sat g.Y M) :
    ∀ a b c, M a b c ↔ (∃ e, M a b e) ∧ g.Share a b c := by
  intro a b c
  constructor
  · exact fun h => ⟨⟨c,h⟩,(st a b c h).2.1⟩
  · rintro ⟨⟨e,he⟩,hc⟩
    have ne := (st a b e he).1
    have go : ∀ u v, Reach (g.Inside a b) u v → M a b u → M a b v := by
      intro u v h
      induction h with
      | refl => exact id
      | @tail j k _ step ih =>
        intro mark
        rcases step with ⟨_,hk,x|y⟩
        · exact sx a b k ne hk (.tail (.refl _) ⟨j,g.lx.2.1 _ _ x,ih mark⟩)
        · exact sy a b k ne hk (.tail (.refl _) ⟨j,g.ly.2.1 _ _ y,ih mark⟩)
    exact go e c (conn a b ne e c (st a b e he).2.1 hc) he

end Layout

-- Equivalence induced by strict marks at a full context.
abbrev Marks (I J : View F) (V : Type) := Key I J V → Key I J V → Ctx I J V → Prop
def inducedRel (d : Table F D V) (I J : View F) (M : Marks I J V) : Bin D :=
  fun r s => ctx d I J r = ctx d I J s ∧
    (key d I J r = key d I J s ∨ M (key d I J r) (key d I J s) (ctx d I J r))

theorem inducedLaw (d : Table F D V) (I J : View F) (M : Marks I J V)
    (st : (layout d I J).Strict M) (sx : (layout d I J).Sat (layout d I J).X M) :
    Law (inducedRel d I J M) := by
  let k := key d I J
  let z := ctx d I J
  let g := layout d I J
  let P := fun c a b => ∃ e, g.X c e ∧ M a b e
  have step : ∀ r s, inducedRel d I J M r s → Reach (P (z r)) (k r) (k s) := by
    intro r s h
    rcases h.2 with eq | m
    · change k r = k s at eq
      rw [eq]
      exact .refl _
    · exact .tail (.refl _) ⟨z r,g.lx.1 _,m⟩
  refine ⟨fun _ => ⟨rfl,.inl rfl⟩,?_,?_⟩
  · intro r s h
    refine ⟨h.1.symm,?_⟩
    rcases h.2 with eq | m
    · exact .inl eq.symm
    · right
      rw [← h.1]
      exact (st _ _ _ m).2.2
  · intro r s t h j
    have e : z r = z t := h.1.trans j.1
    refine ⟨e,?_⟩
    by_cases eq : k r = k t
    · exact .inl eq
    · right
      have mid : z r = z s := h.1
      have tail := step s t j
      rw [← mid] at tail
      exact sx (k r) (k t) (z r) eq ⟨⟨r,rfl,rfl⟩,⟨t,rfl,e.symm⟩⟩
        ((step r s h).trans tail)

end UF
