import Init

/-!
The integer arithmetic of three labelled binary pair reports.
The eight axis types in cube order are g, z, y, k, x, j, i, h.
Each additional three-line plane contributes two ambient dimensions,
one to each of a, b, c and zero to p, q, r. In the geometric construction,
h is the common dimension, g the codimension of the span and d the defect.

This file proves statements about block counts. The geometric interpretation
and the real-valued coupling problem require separate arguments.
-/

namespace RangeBounds

/-- Ambient count, three one-bit counts, then AB, AC, BC counts at 11. -/
structure Reports where
  n : Int
  a : Int
  b : Int
  c : Int
  p : Int
  q : Int
  r : Int

variable (m : Reports)

def Reports.U := min m.p (min m.q m.r)
def Reports.V := min (m.n - m.a - m.b + m.p)
    (min (m.n - m.a - m.c + m.q) (m.n - m.b - m.c + m.r))
def Reports.S := m.n - m.a - m.b - m.c + m.p + m.q + m.r

/-- Only nonnegative multiplicities and their original accounting equations. -/
def Blocks (h g d : Int) : Prop :=
  ∃ x y z i j k : Int,
    0 ≤ h ∧ 0 ≤ g ∧ 0 ≤ d ∧
    0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧
    m.n = g + x + y + z + i + j + k + h + 2*d ∧
    m.a = x + i + j + h + d ∧ m.b = y + i + k + h + d ∧
    m.c = z + j + k + h + d ∧ m.p = i + h ∧ m.q = j + h ∧ m.r = k + h

/-- A rectangle cut by one diagonal. No marginal validity hypothesis is needed. -/
theorem rectangle (h g d : Int) :
    Blocks m h g d ↔
    0 ≤ h ∧ h ≤ m.U ∧ 0 ≤ g ∧ g ≤ m.V ∧ 0 ≤ d ∧ d = h + g - m.S := by
  unfold Blocks Reports.U Reports.V Reports.S
  constructor
  · rintro ⟨x, y, z, i, j, k, H⟩
    omega
  · intro H
    refine ⟨m.n - m.b - m.c + m.r - g, m.n - m.a - m.c + m.q - g,
      m.n - m.a - m.b + m.p - g, m.p - h, m.q - h, m.r - h, ?_⟩
    omega

/-- At fixed defect, all integer heights on the corresponding diagonal occur. -/
theorem slice (h d : Int) :
    (∃ g, Blocks m h g d) ↔
    0 ≤ d ∧ max 0 (m.S + d - m.V) ≤ h ∧ h ≤ min m.U (m.S + d) := by
  constructor
  · rintro ⟨g, H⟩
    rw [rectangle] at H
    omega
  · intro H
    exact ⟨m.S + d - h, (rectangle m _ _ _).mpr (by omega)⟩

/-- The lower and upper defect bounds describe the whole integer projection. -/
theorem defect_range (d : Int) :
    (∃ h g, Blocks m h g d) ↔
    0 ≤ m.U ∧ 0 ≤ m.V ∧ max 0 (-m.S) ≤ d ∧ d ≤ m.U + m.V - m.S := by
  constructor
  · rintro ⟨h, g, H⟩
    rw [rectangle] at H
    omega
  · intro H
    exact ⟨min m.U (m.S + d), (slice m _ _).mpr (by omega)⟩

def Geometric (h : Int) : Prop := ∃ g d, Blocks m h g d
def Ordinary (h : Int) : Prop := ∃ g, Blocks m h g 0

theorem geometric_iff (h : Int) :
    Geometric m h ↔ 0 ≤ m.V ∧ max 0 (m.S - m.V) ≤ h ∧ h ≤ m.U := by
  constructor
  · rintro ⟨g, d, H⟩
    rw [rectangle] at H
    omega
  · intro H
    exact ⟨m.V, h + m.V - m.S, (rectangle m _ _ _).mpr (by omega)⟩

theorem ordinary_iff (h : Int) :
    Ordinary m h ↔ max 0 (m.S - m.V) ≤ h ∧ h ≤ min m.U m.S := by
  unfold Ordinary
  rw [slice]
  omega

def UniqueOrdinary : Prop := ∃ h, Ordinary m h ∧ ∀ k, Ordinary m k → k = h
def Varies : Prop := ∃ h k, Geometric m h ∧ Geometric m k ∧ h < k

/-- A diagonal contains one point exactly at a corner or on a collapsed rectangle. -/
theorem unique_iff :
    UniqueOrdinary m ↔
    0 ≤ m.U ∧ 0 ≤ m.V ∧ 0 ≤ m.S ∧ m.S ≤ m.U + m.V ∧
    (m.U = 0 ∨ m.V = 0 ∨ m.S = 0 ∨ m.S = m.U + m.V) := by
  constructor
  · rintro ⟨h, hh, only⟩
    rw [ordinary_iff] at hh
    have lo := only (max 0 (m.S - m.V)) ((ordinary_iff m _).mpr (by omega))
    have hi := only (min m.U m.S) ((ordinary_iff m _).mpr (by omega))
    omega
  · intro H
    refine ⟨min m.U m.S, (ordinary_iff m _).mpr (by omega), ?_⟩
    intro k hk
    rw [ordinary_iff] at hk
    omega

theorem varies_iff :
    Varies m ↔ 0 < m.U ∧ 0 ≤ m.V ∧ m.S < m.U + m.V := by
  constructor
  · rintro ⟨h, k, hh, hk, _⟩
    rw [geometric_iff] at hh hk
    omega
  · intro H
    exact ⟨m.U - 1, m.U, (geometric_iff m _).mpr (by omega),
      (geometric_iff m _).mpr (by omega), by omega⟩

/-- Includes the extra boundary family with a zero pair entry at 00. -/
theorem unique_and_varies_iff :
    UniqueOrdinary m ∧ Varies m ↔
    0 < m.U ∧ 0 ≤ m.V ∧ (m.S = 0 ∨ (m.V = 0 ∧ 0 < m.S ∧ m.S < m.U)) := by
  rw [unique_iff, varies_iff]
  omega

#print axioms rectangle
#print axioms slice
#print axioms defect_range
#print axioms geometric_iff
#print axioms ordinary_iff
#print axioms unique_iff
#print axioms varies_iff
#print axioms unique_and_varies_iff

end RangeBounds
