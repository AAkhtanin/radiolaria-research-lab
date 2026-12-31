import UF_Result

-- Type-check the public claims with arbitrary parameters and no unproved premises.
namespace UF.Accept
variable {F D V K C T : Type}

theorem check_rows (d : Table F D V) (I J : View F) :
    Negative d I J ↔ (layout d I J).MarkTransfer :=
  row_bridge d I J

theorem check_marks (g : Layout K C) :
    g.MarkTransfer ↔ g.Overlaps ∧ g.Cycles :=
  mark_bridge g

theorem check_negative (d : Table F D V) (I J : View F) :
    (∀ R, Law R → FixN d I R → FixN d J R → FixN d (Meet I J) R) ↔
    ((layout d I J).Overlaps ∧ CycleOK (layout d I J).Edge (layout d I J).Slice) :=
  negative_iff d I J

theorem check_pair (d : Table F D V) (c : Clock T) (I J : View F) :
    (∀ p : T → Bin D, Admissible c p → Supports d c p I → Supports d c p J →
      Supports d c p (Meet I J)) ↔
    (C1 d I J ∧ (layout d I J).Overlaps ∧ (layout d I J).Cycles) :=
  pair_iff d c I J

theorem check_least (d : Table F D V) (c : Clock T) :
    (∀ p : T → Bin D, Admissible c p →
      ∃ W, Supports d c p W ∧ ∀ S, Supports d c p S → Sub W S) ↔
    (∀ (W : View F) (a b : F), ¬ W a → ¬ W b → a ≠ b →
      C1 d (AddOne W a) (AddOne W b) ∧ C2 d (AddOne W a) (AddOne W b) ∧
        C3 d (AddOne W a) (AddOne W b)) :=
  least_iff d c

end UF.Accept

#print UF.negative_iff
#print UF.pair_iff
#print UF.least_iff
#print axioms UF.row_bridge
#print axioms UF.mark_bridge
#print axioms UF.negative_iff
#print axioms UF.pair_iff
#print axioms UF.least_iff
#print axioms UF.Accept.check_least
