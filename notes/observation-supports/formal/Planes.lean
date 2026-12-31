import RangeBounds

/- An Example 6.5 plane adds two ambient dimensions and one to each
   subspace dimension. Its three pair intersections all vanish. -/
namespace RangeBounds

def extend (m : Reports) (j : Int) : Reports :=
  ⟨m.n+2*j,m.a+j,m.b+j,m.c+j,m.p,m.q,m.r⟩

theorem invariants (m : Reports) (j : Int) :
    (extend m j).U = m.U ∧ (extend m j).V = m.V ∧
    (extend m j).S = m.S - j := by
  unfold Reports.U Reports.V Reports.S extend
  dsimp
  omega

theorem add_strip (m : Reports) (j : Int) :
    extend (extend m j) (-j) = m := by
  obtain ⟨n,a,b,c,p,q,r⟩ := m
  change Reports.mk (n+2*j+2*(-j)) (a+j+(-j)) (b+j+(-j)) (c+j+(-j)) p q r =
    Reports.mk n a b c p q r
  rw [show n+2*j+2*(-j) = n by omega, show a+j+(-j) = a by omega,
      show b+j+(-j) = b by omega, show c+j+(-j) = c by omega]

-- In the full rectangle, extension and removal are inverse on the
-- feasible (h,g) pairs. The exact defect shifts by j.
theorem shift (m : Reports) (j : Int) (pos : 0 ≤ j) (base : m.S = 0)
    (h g d : Int) :
    Blocks (extend m j) h g d ↔ Blocks m h g (d-j) := by
  obtain ⟨hu,hv,hs⟩ := invariants m j
  rw [rectangle, rectangle, hu, hv, hs, base]
  omega

theorem forced_planes (m : Reports) (j : Int) (bad : m.S = -j) (pos : 0 < j) :
    (extend m (-j)).S = 0 ∧
    (∀ h, ¬ Ordinary m h) ∧
    (∀ h g d, Blocks m h g d → j ≤ d ∧ Blocks (extend m (-j)) h g (d-j)) := by
  have z : (extend m (-j)).S = 0 := by rw [(invariants m (-j)).2.2, bad]; omega
  refine ⟨z, ?_, ?_⟩
  · intro h
    rw [ordinary_iff, bad]
    omega
  · intro h g d ok
    have orig : extend (extend m (-j)) j = m := by
      simpa only [show -(-j) = j by omega] using add_strip m (-j)
    have s := shift (extend m (-j)) j (by omega) z h g d
    rw [orig] at s
    refine ⟨?_,s.mp ok⟩
    rw [rectangle] at ok
    omega

theorem full_box (m : Reports) (zero : m.S = 0) (h g : Int) :
    (∃ d, Blocks m h g d) ↔ 0 ≤ h ∧ h ≤ m.U ∧ 0 ≤ g ∧ g ≤ m.V := by
  constructor
  · rintro ⟨d,e⟩
    rw [rectangle] at e
    omega
  · intro e
    exact ⟨h+g,(rectangle m h g _).mpr (by omega)⟩

#print axioms invariants
#print axioms add_strip
#print axioms shift
#print axioms forced_planes
#print axioms full_box
end RangeBounds
