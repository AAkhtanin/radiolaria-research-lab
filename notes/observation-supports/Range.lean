/-
  Exact integer intervals for a binary three-way problem, in dimension units.
  a,b,c are one-bit counts. p,q,r are 11 counts on AB,AC,BC.
  h is the proposed 111 count. t counts two-dimensional three-line blocks.
  Theorems about integer multiplicities, with no linear algebra assumed.
  The connection to vector spaces, including the fixed A,B claim, is a
  separate argument in RANGE.md. No imports or external libraries.
-/
namespace RangeCheck
variable (n a b c p q r h t : Int)

def PairOK : Prop :=
  0 ≤ p ∧ p ≤ a ∧ p ≤ b ∧ a + b - p ≤ n ∧
  0 ≤ q ∧ q ≤ a ∧ q ≤ c ∧ a + c - q ≤ n ∧
  0 ≤ r ∧ r ≤ b ∧ r ≤ c ∧ b + c - r ≤ n

def Between : Prop :=
  0 ≤ h ∧ p + q - a ≤ h ∧ p + r - b ≤ h ∧ q + r - c ≤ h ∧
  h ≤ p ∧ h ≤ q ∧ h ≤ r

def cap : Int := n - a - b - c + p + q + r

-- u=000, x=100, y=010, z=001, i=110, j=101, k=011. A plane
-- contributes two units of dimension and one to each singleton marginal.
def Blocks : Prop :=
  ∃ u x y z i j k : Int,
    0 ≤ u ∧ 0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ z ∧ 0 ≤ i ∧ 0 ≤ j ∧ 0 ≤ k ∧
    0 ≤ h ∧ 0 ≤ t ∧
    n = u+x+y+z+i+j+k+h+2*t ∧
    a = x+i+j+h+t ∧ b = y+i+k+h+t ∧ c = z+j+k+h+t ∧
    p = i+h ∧ q = j+h ∧ r = k+h

theorem block_criterion :
    Blocks n a b c p q r h t ↔
    Between a b c p q r h ∧ 0 ≤ t ∧ h - cap n a b c p q r ≤ t ∧
    t ≤ a-p-q+h ∧ t ≤ b-p-r+h ∧ t ≤ c-q-r+h := by
  unfold Blocks Between cap
  constructor
  · rintro ⟨u,x,y,z,i,j,k,H⟩
    omega
  · intro H
    refine ⟨n-a-b-c+p+q+r-h+t, a-p-q+h-t, b-p-r+h-t, c-q-r+h-t, p-h, q-h, r-h, ?_⟩
    omega

theorem ordinary :
    Blocks n a b c p q r h 0 ↔
    Between a b c p q r h ∧ h ≤ cap n a b c p q r := by
  rw [block_criterion]
  unfold Between
  omega

theorem geometric_counts (valid : PairOK n a b c p q r) :
    (∃ d, Blocks n a b c p q r h d) ↔ Between a b c p q r h := by
  constructor
  · rintro ⟨d,H⟩
    exact ((block_criterion _ _ _ _ _ _ _ _ _).mp H).1
  · intro H
    refine ⟨max 0 (h-cap n a b c p q r), ?_⟩
    rw [block_criterion]
    unfold PairOK at valid
    unfold Between at H ⊢
    unfold cap
    omega

#print axioms block_criterion
#print axioms ordinary
#print axioms geometric_counts
end RangeCheck
