import UF_Tools

/-!
# From context-dependent marks to the criterion on the key graph

The two necessary conditions use different choices of marks. For cycles
they are uniform on each edge. For overlap connectivity they are confined
to one connected component of the overlap of a single pair of keys.
-/

namespace UF
variable {K C : Type}

namespace Layout
variable (g : Layout K C)

/-- Mark a selected edge at every full context shared by its endpoints. -/
def paint (P : Bin K) (a b : K) (c : C) : Prop := P a b ∧ g.Share a b c

theorem paint_strict {P : Bin K} (sym : ∀ {a b}, P a b → P b a)
    (sub : ∀ {a b}, P a b → g.Edge a b) : g.Strict (g.paint P) := by
  intro a b c h
  exact ⟨(sub h.1).1, h.2, sym h.1, h.2.2, h.2.1⟩

/-- A slice can be represented by any context in the same axis class.
In the forward direction the closing edge may be witnessed at a different
full context e. Every step of the path must then be reindexed at e. -/
private theorem paint_axis {P : Bin K} (sub : ∀ {a b}, P a b → g.Edge a b)
    (B : Bin C) (law : Law B) (tag : C → Sum C C)
    (rep : ∀ c e, g.side (tag c) e ↔ B c e) :
    g.Sat B (g.paint P) ↔
      ∀ c, Closed (g.Slice (tag c)) (fun a b => P a b ∧ g.Slice (tag c) a b) := by
  constructor
  · intro sat c a b closing path
    obtain ⟨e, shared, same⟩ := closing.2
    have ec := law.2.1 c e ((rep c e).mp same)
    refine ⟨?_, closing⟩
    suffices g.paint P a b e from this.1
    apply sat a b e closing.1 shared
    refine reachMap ?_ path
    rintro u v ⟨mark, _, d, common, side⟩
    exact ⟨d, law.2.2 e c d ec ((rep c d).mp side), mark, common⟩
  · intro closed a b c ne shared path
    have closing : g.Slice (tag c) a b :=
      ⟨ne, c, shared, (rep c c).mpr (law.1 c)⟩
    refine ⟨(closed c a b closing ?_).1, shared⟩
    refine reachMap ?_ path
    rintro u v ⟨e, eq, mark, common⟩
    exact ⟨mark, (sub mark).1, e, common, (rep c e).mpr eq⟩

theorem paint_local {P : Bin K} (sub : ∀ {a b}, P a b → g.Edge a b) :
    g.Sat g.X (g.paint P) ∧ g.Sat g.Y (g.paint P) ↔ ClosedIn g.Slice P := by
  have x := g.paint_axis sub g.X g.lx Sum.inl (fun _ _ => Iff.rfl)
  have y := g.paint_axis sub g.Y g.ly Sum.inr (fun _ _ => Iff.rfl)
  constructor
  · intro localSat label
    cases label with
    | inl c => exact x.mp localSat.1 c
    | inr c => exact y.mp localSat.2 c
  · intro all
    exact ⟨x.mpr (fun c => all (.inl c)), y.mpr (fun c => all (.inr c))⟩

theorem paint_global {P : Bin K} (sub : ∀ {a b}, P a b → g.Edge a b) :
    g.Sat AllRel (g.paint P) ↔ Closed g.Edge P := by
  constructor
  · rintro sat a b ⟨ne, c, shared⟩ path
    suffices g.paint P a b c from this.1
    apply sat a b c ne shared
    refine reachMap ?_ path
    intro u v mark
    obtain ⟨e, common⟩ := (sub mark).2
    exact ⟨e, trivial, mark, common⟩
  · intro closed a b c ne shared path
    refine ⟨closed a b ⟨ne, c, shared⟩ ?_, shared⟩
    refine reachMap ?_ path
    rintro _ _ ⟨_, _, mark, _⟩
    exact mark

/-- The cyclic obstruction is necessary independently of connectivity. -/
theorem cycles_of_transfer (transfer : g.MarkTransfer) : g.Cycles := by
  apply g.cycle_rule.mpr
  intro P sym sub closed
  obtain ⟨sx, sy⟩ := (g.paint_local sub).mpr closed
  exact (g.paint_global sub).mp (transfer _ (g.paint_strict sym sub) sx sy)

/-- Once each overlap is connected, saturation on both axes makes every
mark uniform. The graph rule can then be used on the projected marks. -/
theorem transfer_of_conditions (conn : g.Overlaps) (cycles : g.Cycles) :
    g.MarkTransfer := by
  intro M st sx sy
  let P : Bin K := fun a b => ∃ e, M a b e
  have sym : ∀ {a b}, P a b → P b a := by
    rintro a b ⟨e, mark⟩
    exact ⟨e, (st a b e mark).2.2⟩
  have sub : ∀ {a b}, P a b → g.Edge a b := by
    rintro a b ⟨e, mark⟩
    have h := st a b e mark
    exact ⟨h.1, e, h.2.1⟩
  have uniformM : M = g.paint P :=
    funext fun a => funext fun b => funext fun c =>
      propext (g.uniform conn st sx sy a b c)
  rw [uniformM] at sx sy ⊢
  exact (g.paint_global sub).mpr
    (g.cycle_rule.mp cycles P sym sub ((g.paint_local sub).mp ⟨sx, sy⟩))

/-! ## Necessity of connected overlaps -/

private def pair (a b u v : K) : Prop := (u = a ∧ v = b) ∨ (u = b ∧ v = a)

/-- For a relation supported on a single unordered pair, every two
successive steps cancel. A path between distinct vertices is one step. -/
private theorem pair_step {a b : K} (ne : a ≠ b) {P : Bin K}
    (onlyPair : ∀ u v, P u v → pair a b u v)
    {u v : K} (diff : u ≠ v) (path : Reach P u v) : P u v := by
  have cancel : ∀ i j k, P i j → P j k → i = k := by
    intro i j k ij jk
    rcases onlyPair i j ij with ⟨ia, jb⟩ | ⟨ib, ja⟩
    · rcases onlyPair j k jk with ⟨ja, _⟩ | ⟨_, ka⟩
      · exact False.elim (ne (ja.symm.trans jb))
      · exact ia.trans ka.symm
    · rcases onlyPair j k jk with ⟨_, kb⟩ | ⟨jb, _⟩
      · exact ib.trans kb.symm
      · exact False.elim (ne (ja.symm.trans jb))
  have reduce : ∀ w, Reach P u w → u = w ∨ P u w := by
    intro w h
    induction h with
    | refl => exact .inl rfl
    | tail _ last ih =>
      cases ih with
      | inl eq => exact .inr (eq.symm ▸ last)
      | inr first => exact .inl (cancel _ _ _ first last)
  exact (reduce v path).resolve_left diff

/-- Mark just one connected component of the overlap of a and b. -/
private def component (a b : K) (start : C) (u v : K) (e : C) : Prop :=
  pair a b u v ∧ Reach (g.Inside a b) start e

private theorem component_strict {a b : K} {start : C}
    (ne : a ≠ b) (base : g.Share a b start) :
    g.Strict (g.component a b start) := by
  intro u v c mark
  have shared : g.Share a b c := by
    have path := mark.2
    cases path with
    | refl => exact base
    | tail _ step => exact step.2.1
  obtain ⟨o, path⟩ := mark
  rcases o with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨ne, shared, .inr ⟨rfl, rfl⟩, path⟩
  · exact ⟨Ne.symm ne, ⟨shared.2, shared.1⟩, .inl ⟨rfl, rfl⟩, path⟩

private theorem component_sat {a b : K} {start : C}
    (ne : a ≠ b) (base : g.Share a b start) (B : Bin C)
    (axis : ∀ c e, B c e → g.X e c ∨ g.Y e c) :
    g.Sat B (g.component a b start) := by
  intro u v c diff shared path
  have one := pair_step ne (fun _ _ step => ?_) diff path
  · obtain ⟨e, side, orient, inside⟩ := one
    refine ⟨orient, .tail inside ?_⟩
    have atE : g.Share a b e :=
      (g.component_strict ne base a b e ⟨.inl ⟨rfl, rfl⟩, inside⟩).2.1
    refine ⟨atE, ?_, axis c e side⟩
    rcases orient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact shared
    · exact ⟨shared.2, shared.1⟩
  · obtain ⟨_, _, h, _⟩ := step
    exact h

/-- A global transfer fills the whole overlap starting with just one
component. Since the marks are unchanged, every common context is reached. -/
theorem overlaps_of_transfer (transfer : g.MarkTransfer) : g.Overlaps := by
  intro a b ne c e base target
  have sx := g.component_sat ne base g.X (fun u v h => .inl (g.lx.2.1 u v h))
  have sy := g.component_sat ne base g.Y (fun u v h => .inr (g.ly.2.1 u v h))
  have global := transfer _ (g.component_strict ne base) sx sy
  have step : g.component a b c a b c := ⟨.inl ⟨rfl, rfl⟩, .refl _⟩
  exact (global a b e ne target (.tail (.refl _) ⟨c, trivial, step⟩)).2

end Layout

theorem mark_bridge (g : Layout K C) : MarkBridge g := by
  unfold MarkBridge
  constructor
  · intro transfer
    exact ⟨g.overlaps_of_transfer transfer, g.cycles_of_transfer transfer⟩
  · intro conditions
    exact g.transfer_of_conditions conditions.1 conditions.2

end UF
