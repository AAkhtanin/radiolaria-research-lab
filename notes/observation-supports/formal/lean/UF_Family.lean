import Init

namespace UF

variable {F : Type}

def Covered (F : Type) : Prop := ∃ xs : List F, ∀ i : F, i ∈ xs

def Sub (A B : F → Prop) : Prop := ∀ i, A i → B i

def AddOne (W : F → Prop) (a : F) : F → Prop := fun i => W i ∨ i = a

def IsUp (P : (F → Prop) → Prop) : Prop :=
  ∀ A B, Sub A B → P A → P B

def HasLeast (P : (F → Prop) → Prop) : Prop :=
  ∃ W, P W ∧ ∀ S, P S → Sub W S

def Squares (P : (F → Prop) → Prop) : Prop :=
  ∀ (W : F → Prop) (a b : F), ¬ W a → ¬ W b → a ≠ b →
    P (AddOne W a) → P (AddOne W b) → P W

-- Extend an unsupported set, keeping it unsupported. At the end every
-- omitted field on the list would make it supported if added.
private theorem extend_bad (P : (F → Prop) → Prop) (up : IsUp P)
    (xs : List F) (B : F → Prop) (bad : ¬ P B) :
    ∃ W, Sub B W ∧ ¬ P W ∧ ∀ i ∈ xs, ¬ W i → P (AddOne W i) := by
  induction xs generalizing B with
  | nil =>
      refine ⟨B, fun _ hi => hi, bad, ?_⟩
      intro i hi
      cases hi
  | cons x xs ih =>
      by_cases hx : P (AddOne B x)
      · obtain ⟨W, bw, hw, rest⟩ := ih B bad
        refine ⟨W, bw, hw, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · intro _
          exact up _ _ (fun j hj => Or.imp (bw j) id hj) hx
        · exact rest i mem
      · obtain ⟨W, bw, hw, rest⟩ := ih (AddOne B x) hx
        refine ⟨W, fun j hj => bw j (.inl hj), hw, ?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with rfl | mem
        · exact fun miss => False.elim (miss (bw _ (.inr rfl)))
        · exact rest i mem

theorem least_iff_squares {F : Type} (P : (F → Prop) → Prop)
    (fin : Covered F) (up : IsUp P) (top : P (fun _ => True)) :
    HasLeast P ↔ Squares P := by
  constructor
  · rintro ⟨L, hl, least⟩ W a b _ _ ne ha hb
    refine up L W ?_ hl
    intro i hi
    rcases least _ ha i hi with wi | ia
    · exact wi
    rcases least _ hb i hi with wi | ib
    · exact wi
    exact False.elim (ne (ia.symm.trans ib))
  · intro sq
    let core : F → Prop := fun i => ∀ S : F → Prop, P S → S i
    refine ⟨core, ?_, fun S hs i hi => hi S hs⟩
    apply Classical.byContradiction
    intro bad
    obtain ⟨xs, cover⟩ := fin
    obtain ⟨W, cw, hw, maximal⟩ := extend_bad P up xs core bad
    have missing : ∃ a, ¬ W a := by
      apply Classical.byContradiction
      intro none
      exact hw (up _ W (fun i _ =>
        Classical.byContradiction fun ni => none ⟨i, ni⟩) top)
    obtain ⟨a, na⟩ := missing
    -- Two distinct missing fields would violate the square implication.
    -- Thus every support must contain a, or it would be contained in W.
    apply na
    apply cw a
    intro S hs
    apply Classical.byContradiction
    intro absent
    apply hw
    refine up S W ?_ hs
    intro b sb
    apply Classical.byContradiction
    intro nb
    have ne : a ≠ b := fun e => absent (e.symm ▸ sb)
    exact hw (sq W a b na nb ne (maximal a (cover a) na) (maximal b (cover b) nb))

end UF
