import Init

/-!
Exact completions of the eight-row reports and single-row presence queries.
This file separates D0 from the other completions by arithmetic alone.
The graph verdicts (failure on D0, success on D1 and D2 on occupied rows)
are a separate claim, neither assumed nor proved here.
-/

namespace EightRowQueries

-- Four nonnegative counts in yz order 00, 01, 10, 11.
structure Block where
  n00 : Nat
  n01 : Nat
  n10 : Nat
  n11 : Nat
  deriving DecidableEq

-- Four blocks in kx order 00, 01, 10, 11. Thus there are 16 free cells.
structure Counts where
  b00 : Block
  b01 : Block
  b10 : Block
  b11 : Block
  deriving DecidableEq

def Block.margins (b : Block) (y0 y1 z0 z1 : Nat) : Prop :=
  b.n00 + b.n01 = y0 ∧ b.n10 + b.n11 = y1 ∧
  b.n00 + b.n10 = z0 ∧ b.n01 + b.n11 = z1

def Reports (t : Counts) : Prop :=
  t.b00.margins 2 1 2 1 ∧ t.b01.margins 1 1 1 1 ∧
  t.b10.margins 1 1 1 1 ∧ t.b11.margins 0 1 1 0 ∧
  t.b00.n00 + t.b01.n00 + t.b10.n00 + t.b11.n00 = 2 ∧
  t.b00.n01 + t.b01.n01 + t.b10.n01 + t.b11.n01 = 2 ∧
  t.b00.n10 + t.b01.n10 + t.b10.n10 + t.b11.n10 = 3 ∧
  t.b00.n11 + t.b01.n11 + t.b10.n11 + t.b11.n11 = 1

def Block.simple (b : Block) : Prop :=
  b.n00 ≤ 1 ∧ b.n01 ≤ 1 ∧ b.n10 ≤ 1 ∧ b.n11 ≤ 1

def DistinctReports (t : Counts) : Prop :=
  Reports t ∧ t.b00.simple ∧ t.b01.simple ∧ t.b10.simple ∧ t.b11.simple

def D0 : Counts := ⟨⟨1,1,1,0⟩, ⟨0,1,1,0⟩, ⟨1,0,0,1⟩, ⟨0,0,1,0⟩⟩
def D1 : Counts := ⟨⟨1,1,1,0⟩, ⟨1,0,0,1⟩, ⟨0,1,1,0⟩, ⟨0,0,1,0⟩⟩
def D2 : Counts := ⟨⟨2,0,0,1⟩, ⟨0,1,1,0⟩, ⟨0,1,1,0⟩, ⟨0,0,1,0⟩⟩

theorem different : D0 ≠ D1 ∧ D0 ≠ D2 ∧ D1 ≠ D2 := by decide

private theorem first (b : Block) (m : b.margins 2 1 2 1) :
    b = ⟨1,1,1,0⟩ ∨ b = ⟨2,0,0,1⟩ := by
  cases b
  simp only [Block.margins, Block.mk.injEq] at *
  omega

private theorem middle (b : Block) (m : b.margins 1 1 1 1) :
    b = ⟨1,0,0,1⟩ ∨ b = ⟨0,1,1,0⟩ := by
  cases b
  simp only [Block.margins, Block.mk.injEq] at *
  omega

private theorem lastBlock (b : Block) (m : b.margins 0 1 1 0) :
    b = ⟨0,0,1,0⟩ := by
  cases b
  simp only [Block.margins, Block.mk.injEq] at *
  omega

-- Filter the eight remaining block choices by the yz totals.
theorem completions (t : Counts) : Reports t ↔ t = D0 ∨ t = D1 ∨ t = D2 := by
  constructor
  · obtain ⟨a,b,c,d⟩ := t
    rintro ⟨ma,mb,mc,md,yz⟩
    obtain rfl := lastBlock d md
    rcases first a ma with rfl | rfl <;>
      rcases middle b mb with rfl | rfl <;>
      rcases middle c mc with rfl | rfl <;>
      revert yz <;> decide
  · rintro (rfl | rfl | rfl) <;> unfold Reports Block.margins <;> decide

theorem distinct_completions (t : Counts) : DistinctReports t ↔ t = D0 ∨ t = D1 := by
  unfold DistinctReports
  rw [completions]
  constructor
  · rintro ⟨rfl | rfl | rfl, h⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact False.elim (Nat.not_succ_le_self 1 h.1.1)
  · rintro (rfl | rfl) <;> unfold Block.simple <;> decide

structure Row where
  k : Bool
  x : Bool
  y : Bool
  z : Bool

def present (t : Counts) (r : Row) : Bool :=
  let b := if r.k then (if r.x then t.b11 else t.b10)
           else (if r.x then t.b01 else t.b00)
  let n := if r.y then (if r.z then b.n11 else b.n10)
           else (if r.z then b.n01 else b.n00)
  decide (0 < n)

-- An answer matching D0 identifies D0 among all allowed completions.
def Separates (allowed : Counts → Prop) (r : Row) : Prop :=
  ∀ t, allowed t → (present t r = present D0 r ↔ t = D0)

-- The four robust questions are precisely 1000, 1001, 1010 and 1011.
theorem robust_queries (r : Row) :
    Separates Reports r ↔ r.k = true ∧ r.x = false := by
  simp only [Separates, completions, or_imp, forall_and, forall_eq,
    different.1.symm, different.2.1.symm, iff_false, iff_self, true_and]
  obtain ⟨k,x,y,z⟩ := r
  cases k <;> cases x <;> cases y <;> cases z <;> decide

-- Under distinctness the four questions in block 01 also work.
theorem distinct_queries (r : Row) :
    Separates DistinctReports r ↔ r.k ≠ r.x := by
  simp only [Separates, distinct_completions, or_imp, forall_and, forall_eq,
    different.1.symm, iff_false, iff_self, true_and]
  obtain ⟨k,x,y,z⟩ := r
  cases k <;> cases x <;> cases y <;> cases z <;> decide

def q0100 : Row := ⟨false,true,false,false⟩
def q1000 : Row := ⟨true,false,false,false⟩

theorem two_questions :
    Separates DistinctReports q0100 ∧ ¬ Separates Reports q0100 ∧
    Separates DistinctReports q1000 ∧ Separates Reports q1000 ∧
    present D0 q0100 = false ∧ present D1 q0100 = true ∧ present D2 q0100 = false ∧
    present D0 q1000 = true ∧ present D1 q1000 = false ∧ present D2 q1000 = false := by
  rw [distinct_queries, robust_queries, distinct_queries, robust_queries]
  decide

end EightRowQueries

#print axioms EightRowQueries.different
#print axioms EightRowQueries.completions
#print axioms EightRowQueries.distinct_completions
#print axioms EightRowQueries.robust_queries
#print axioms EightRowQueries.distinct_queries
#print axioms EightRowQueries.two_questions
