import UF_Rows
import UF_Marks

namespace UF
variable {F D V T : Type}

-- The two bridge theorems are proved in UF_Rows and UF_Marks.
theorem negative_iff (d : Table F D V) (I J : View F) :
    Negative d I J ↔ C2 d I J ∧ C3 d I J :=
  neg_from_bridges d I J (row_bridge d I J) (mark_bridge (layout d I J))

theorem pair_iff (d : Table F D V) (c : Clock T) (I J : View F) :
    Transfer d c I J ↔ Good d I J :=
  pair_from_neg d c I J (negative_iff d I J)

theorem least_iff (d : Table F D V) (c : Clock T) :
    EveryLeast d c ↔ Tests d :=
  global_from_pairs d c (pair_iff d c)

end UF
