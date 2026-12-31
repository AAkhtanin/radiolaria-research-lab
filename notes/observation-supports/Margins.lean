/-
  Binary three-way tables with arbitrary natural counts. No imports.
  Index the even vertices by 000, 011, 101, 110 in that order.
  At the same indices put their odd antipodes 111, 100, 010, 001.
  An edge joins even i to odd j exactly when i ≠ j.
  Each of the twelve cells in the three two-way margins sums one edge.
  Empty entries are allowed in the competing table. Unique means equality
  of all eight counts, with no fixed total or support assumed in advance.
-/
namespace Margins
inductive Idx where
  | a | b | c | d
  deriving DecidableEq
-- Explicit coordinates of the even vertices. Flipping all bits gives
-- the odd vertex at the same index. The edges with distinct indices
-- are exactly the twelve sums obtained by forgetting one coordinate.
abbrev Vertex := Bool × Bool × Bool
def evenVertex : Idx → Vertex
  | .a => (false,false,false)
  | .b => (false,true,true)
  | .c => (true,false,true)
  | .d => (true,true,false)
def flip (v : Vertex) : Vertex := (!v.1, !v.2.1, !v.2.2)
def oddVertex (i : Idx) : Vertex := flip (evenVertex i)
def edge (u v : Vertex) : Prop :=
  (u.1 = v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2) ∨
  (u.1 = v.1 ∧ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2) ∨
  (u.1 ≠ v.1 ∧ u.2.1 = v.2.1 ∧ u.2.2 = v.2.2)
theorem coordinate_edge (i j : Idx) :
    edge (evenVertex i) (oddVertex j) ↔ i ≠ j := by
  cases i <;> cases j <;> unfold edge <;> decide

structure Table where
  e : Idx → Nat
  o : Idx → Nat

def Full (T : Table) :=
  ∀ i j, i ≠ j → 0 < T.e i + T.o j
def Same (T S : Table) :=
  ∀ i j, i ≠ j → T.e i + T.o j = S.e i + S.o j
def Unique (T : Table) :=
  ∀ S, Same T S → ∀ i, T.e i = S.e i ∧ T.o i = S.o i
def OppositeHoles (T : Table) :=
  ∃ i, T.e i = 0 ∧ T.o i = 0 ∧ ∀ j, j ≠ i → 0 < T.e j ∧ 0 < T.o j

-- Equality of all edge sums determines even the four missing cross sums.
private theorem third (i j : Idx) : ∃ r : Idx, r ≠ i ∧ r ≠ j := by
  cases i <;> cases j <;>
    first | exact ⟨Idx.a, by decide, by decide⟩
          | exact ⟨Idx.b, by decide, by decide⟩
          | exact ⟨Idx.c, by decide, by decide⟩

private theorem cancel (a b d : Nat) : a + d = b + d → a = b := by
  induction d with
  | zero => exact fun t => t
  | succ _ ih => exact fun t => ih (Nat.succ.inj t)

private theorem swap (a b c d : Nat) : (a+b)+(c+d) = (a+d)+(c+b) := by
  rw [Nat.add_assoc a b, Nat.add_left_comm b c, Nat.add_comm b d,
      ← Nat.add_left_comm d c, ← Nat.add_assoc a d]

private theorem sumEq {a b c d : Nat} (h : a = b) (g : c = d) : a+c = b+d :=
  (congrArg (fun t => t + c) h).trans (congrArg (Nat.add b) g)

theorem allSums {T S : Table} (h : Same T S) (i j : Idx) :
    T.e i + T.o j = S.e i + S.o j := by
  obtain ⟨r,hr,_⟩ := third i i
  obtain ⟨s,hs,hsr⟩ := third j r
  have h1 := h i r (Ne.symm hr)
  have h2 := h s r hsr
  have h3 := h s j hs
  apply cancel _ _ (T.e s + T.o r)
  exact (swap _ _ _ _).trans
    ((sumEq h1 h3).trans
      ((swap _ _ _ _).trans (congrArg (Nat.add _) h2.symm)))

private theorem move (x y : Nat) (nz : x ≠ 0) : x + y = (x-1) + (y+1) := by
  cases x with
  | zero => exact False.elim (nz rfl)
  | succ n => exact Nat.succ_add n y

private theorem anyZero (v : Idx → Nat) :
    (∃ i, v i = 0) ∨ (∀ i, v i ≠ 0) := by
  by_cases ha : v .a = 0
  · exact .inl ⟨_,ha⟩
  by_cases hb : v .b = 0
  · exact .inl ⟨_,hb⟩
  by_cases hc : v .c = 0
  · exact .inl ⟨_,hc⟩
  by_cases hd : v .d = 0
  · exact .inl ⟨_,hd⟩
  right
  intro i
  cases i
  · exact ha
  · exact hb
  · exact hc
  · exact hd

-- If a parity class has no zero, move a unit from all four of its
-- vertices to the other four. Every two-way margin is unchanged.
theorem zeros {T : Table} (h : Unique T) :
    (∃ i, T.e i = 0) ∧ (∃ j, T.o j = 0) := by
  constructor
  · rcases anyZero T.e with a | a
    · exact a
    · let S : Table := ⟨fun i => T.e i - 1, fun i => T.o i + 1⟩
      have b : Same T S := by
        intro i j _
        have p : T.e i ≠ 0 := a i
        exact move _ _ p
      have q := (h S b Idx.a).2
      exact False.elim (Nat.succ_ne_self _ q.symm)
  · rcases anyZero T.o with a | a
    · exact a
    · let S : Table := ⟨fun i => T.e i + 1, fun i => T.o i - 1⟩
      have b : Same T S := by
        intro i j _
        have p : T.o j ≠ 0 := a j
        exact (Nat.add_comm _ _).trans ((move _ _ p).trans (Nat.add_comm _ _))
      have q := (h S b Idx.a).1
      exact False.elim (Nat.succ_ne_self _ q.symm)

theorem unique_iff (T : Table) :
    Unique T ↔ ((∃ i, T.e i = 0) ∧ (∃ j, T.o j = 0)) := by
  refine ⟨zeros, ?_⟩
  rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩ S h k
  have a := allSums h i j
  have b := allSums h k j
  have c := allSums h i k
  have tot : S.e i + S.o j = 0 := a.symm.trans (sumEq hi hj)
  have si := Nat.eq_zero_of_add_eq_zero_right tot
  have sj := Nat.eq_zero_of_add_eq_zero_left tot
  rw [hj,sj] at b
  rw [hi,si,Nat.zero_add,Nat.zero_add] at c
  exact ⟨b,c⟩

theorem full_unique_iff (T : Table) :
    (Full T ∧ Unique T) ↔ OppositeHoles T := by
  constructor
  · rintro ⟨f,u⟩
    obtain ⟨⟨i,a⟩,⟨j,b⟩⟩ := zeros u
    have same : i = j := by
      by_cases e : i = j
      · exact e
      · have q := f i j e
        exact False.elim (Nat.ne_of_gt q (sumEq a b))
    subst j
    refine ⟨i,a,b,?_⟩
    intro r hr
    have q := f r i hr
    have p := f i r (Ne.symm hr)
    rw [b,Nat.add_zero] at q
    rw [a,Nat.zero_add] at p
    exact ⟨q,p⟩
  · rintro ⟨i,a,b,pos⟩
    refine ⟨?_, (unique_iff T).mpr ⟨⟨i,a⟩,⟨i,b⟩⟩⟩
    intro j k h
    by_cases e : j = i
    · subst j
      have w := (pos k (Ne.symm h)).2
      exact Nat.add_pos_right _ w
    · have w := (pos j e).1
      exact Nat.add_pos_left w _
#print axioms coordinate_edge
#print axioms allSums
#print axioms unique_iff
#print axioms full_unique_iff
end Margins
