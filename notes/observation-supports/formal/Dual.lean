import RangeBounds

/- All counts in dimension units. m records binary pair data.
   A joint count table with corner values t=111 and u=000 is Blocks m t u 0.
   These integer statements do not identify a vector space with a probability
   space. The interpretation using annihilators is given in DUAL.md. -/
namespace RangeBounds

variable (m : Reports) (h g d : Int)

def Both := (∃ u, Blocks m h u 0) ∧ (∃ t, Blocks m t g 0)

theorem separate_iff (realised : Blocks m h g d) :
    Both m h g ↔ d ≤ h ∧ d ≤ g := by
  rw [rectangle] at realised
  constructor
  · rintro ⟨⟨u, hu⟩, ⟨t, ht⟩⟩
    rw [rectangle] at hu ht
    omega
  · intro ok
    exact ⟨⟨g-d, (rectangle m _ _ _).mpr (by omega)⟩,
           ⟨h-d, (rectangle m _ _ _).mpr (by omega)⟩⟩

theorem together_iff (realised : Blocks m h g d) :
    Blocks m h g 0 ↔ d = 0 := by
  rw [rectangle] at realised ⊢
  omega

-- The eight forced binary cells in lexicographic order, indexed by 111.
def cells (t : Int) : List Int :=
  [m.S-t, m.c-m.q-m.r+t, m.b-m.p-m.r+t, m.r-t,
   m.a-m.p-m.q+t, m.q-t, m.p-t, t]

def l1 : List Int → List Int → Int
  | [], [] => 0
  | x :: xs, y :: ys => max (x-y) (y-x) + l1 xs ys
  | _, _ => -1

-- The distance is the L1 count before dividing by 2N.
theorem distance (realised : Blocks m h g d) (t u : Int)
    (primal : Blocks m h u 0) (dual : Blocks m t g 0) :
    h - t = d ∧ g - u = d ∧ l1 (cells m h) (cells m t) = 8*d := by
  rw [rectangle] at realised primal dual
  have hd : h - t = d := by omega
  have gd : g - u = d := by omega
  refine ⟨hd, gd, ?_⟩
  simp only [cells, l1]
  omega

set_option maxHeartbeats 800000 in
theorem sharp_bound (realised : Blocks m h g d) (checks : Both m h g) :
    4*d ≤ m.n ∧ (4*d = m.n ↔
       h = d ∧ g = d ∧ m.a = 2*d ∧ m.b = 2*d ∧ m.c = 2*d ∧
       m.p = d ∧ m.q = d ∧ m.r = d) := by
  have parts := (separate_iff m h g d realised).mp checks
  obtain ⟨x,y,z,i,j,k,H⟩ := realised
  constructor
  · omega
  constructor
  · intro eq
    have hh : h = d := by omega
    have gg : g = d := by omega
    have zero : x + y + z + i + j + k = 0 := by omega
    refine ⟨hh, gg, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro sizes
    omega

def four : Reports := ⟨4,2,2,2,1,1,1⟩

theorem witness :
    Blocks four 1 1 1 ∧ Both four 1 1 ∧ ¬ Blocks four 1 1 0 ∧
    cells four 1 = [0,1,1,0,1,0,0,1] ∧
    cells four 0 = [1,0,0,1,0,1,1,0] := by
  have geo : Blocks four 1 1 1 := (rectangle four 1 1 1).mpr (by decide)
  exact ⟨geo,(separate_iff four 1 1 1 geo).mpr (by decide),
    fun h => (by decide : (1:Int) ≠ 0) ((together_iff four 1 1 1 geo).mp h),
    by decide, by decide⟩

#print axioms separate_iff
#print axioms together_iff
#print axioms distance
#print axioms sharp_bound
#print axioms witness
end RangeBounds
