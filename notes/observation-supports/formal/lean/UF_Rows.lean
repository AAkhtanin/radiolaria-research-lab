import UF_Tools

namespace UF
variable {F D V : Type}

section
variable (d : Table F D V) (I J L : View F) (M : Marks I J V)

-- The part of L outside the key is a block of the full context.
private theorem agree_split (inc : Sub (Meet I J) L) (r s : D) :
    Agree d L r s ↔ key d I J r = key d I J s ∧
      Axis I J L (ctx d I J r) (ctx d I J s) := by
  constructor
  · intro h
    exact ⟨funext (fun i => h i.val (inc i.val i.property)), fun i hi => h i.val hi⟩
  · rintro ⟨hk, hb⟩ i hi
    by_cases m : Meet I J i
    · exact congrFun hk ⟨i, m⟩
    · exact hb ⟨i, m⟩ hi

private theorem outside_of_context (inc : Sub (Meet I J) L) (r s : D)
    (eq : ctx d I J r = ctx d I J s) : Agree d (Outside L) r s :=
  fun i hi => congrFun eq ⟨i, fun h => hi (inc i h)⟩

private theorem context_of_meet (r s : D)
    (b : Axis I J L (ctx d I J r) (ctx d I J s)) (out : Agree d (Outside L) r s) :
    ctx d I J r = ctx d I J s := by
  funext i
  by_cases hi : L i.val
  · exact b i hi
  · exact out i.val hi

-- The parameter c is shared by both subpaths of every concatenation.
private theorem project_join (inc : Sub (Meet I J) L) (st : (layout d I J).Strict M)
    {r s : D} (j : Join (inducedRel d I J M) (Agree d L) r s) :
    Axis I J L (ctx d I J r) (ctx d I J s) ∧
      ∀ c, Axis I J L c (ctx d I J r) →
        Reach (fun a b => ∃ e, Axis I J L c e ∧ M a b e) (key d I J r) (key d I J s) := by
  let k := key d I J
  let z := ctx d I J
  let B := Axis (V := V) I J L
  let P := fun c a b => ∃ e, B c e ∧ M a b e
  let Q := fun u v => B (z u) (z v) ∧ ∀ c, B c (z u) → Reach (P c) (k u) (k v)
  have lb : Law B := axisLaw I J L
  have rev : ∀ c, ∀ {a b}, P c a b → P c b a := by
    rintro c a b ⟨e, h, m⟩
    exact ⟨e, h, (st _ _ _ m).2.2⟩
  have lq : Law Q := by
    refine ⟨fun _ => ⟨lb.1 _, fun _ _ => .refl _⟩, ?_, ?_⟩
    · intro u v h
      have b := lb.2.1 _ _ h.1
      exact ⟨b, fun c hc => (h.2 c (lb.2.2 _ _ _ hc b)).reverse (rev c)⟩
    · intro u v w h t
      exact ⟨lb.2.2 _ _ _ h.1 t.1, fun c hc =>
        (h.2 c hc).trans (t.2 c (lb.2.2 _ _ _ hc h.1))⟩
  refine joinLift lq ?_ ?_ j
  · intro u v h
    have eq : z u = z v := h.1
    refine ⟨by rw [eq]; exact lb.1 _, ?_⟩
    intro c hc
    rcases h.2 with eqk | mark
    · change k u = k v at eqk
      rw [eqk]
      exact .refl _
    · exact .tail (.refl _) ⟨z u, hc, mark⟩
  · intro u v h
    obtain ⟨eqk, b⟩ := (agree_split d I J L inc u v).mp h
    refine ⟨b, ?_⟩
    intro c _
    change k u = k v at eqk
    rw [eqk]
    exact .refl _

-- Each key step has rows at a common context e. Before crossing, move
-- inside the current key to the row at e, preserving the chosen block.
private theorem lift_path (inc : Sub (Meet I J) L) (st : (layout d I J).Strict M)
    (c : Ctx I J V) (r s : D) (cr : ctx d I J r = c) (cs : ctx d I J s = c)
    (p : Reach (fun a b => ∃ e, Axis I J L c e ∧ M a b e) (key d I J r) (key d I J s)) :
    Join (inducedRel d I J M) (Agree d L) r s := by
  let k := key d I J
  let z := ctx d I J
  let B := Axis (V := V) I J L
  let P := fun a b => ∃ e, B c e ∧ M a b e
  have lb : Law B := axisLaw I J L
  have inside : ∀ u v, k u = k v → B c (z u) → B c (z v) → Agree d L u v := by
    intro u v eq hu hv
    exact (agree_split d I J L inc u v).mpr ⟨eq, lb.2.2 _ _ _ (lb.2.1 _ _ hu) hv⟩
  have go : ∀ b, Reach P (k r) b →
      ∃ t, k t = b ∧ B c (z t) ∧ Join (inducedRel d I J M) (Agree d L) r t := by
    intro b path
    induction path with
    | refl => exact ⟨r, rfl, by change B c (ctx d I J r); rw [cr]; exact lb.1 _, .refl _⟩
    | @tail a b _ step ih =>
      obtain ⟨t, kt, bt, j⟩ := ih
      obtain ⟨e, he, m⟩ := step
      obtain ⟨⟨u, ku, zu⟩, ⟨v, kv, zv⟩⟩ := (st a b e m).2.1
      have bu : B c (ctx d I J u) := by rw [zu]; exact he
      have bv : B c (ctx d I J v) := by rw [zv]; exact he
      have cross : inducedRel d I J M u v := by
        refine ⟨zu.trans zv.symm, .inr ?_⟩
        rw [ku, kv, zu]
        exact m
      have move := inside t u (kt.trans ku.symm) bt bu
      exact ⟨v, kv, bv, .trans (.trans j (.right move)) (.left cross)⟩
  obtain ⟨t, kt, bt, j⟩ := go _ p
  have bs : B c (ctx d I J s) := by rw [cs]; exact lb.1 _
  exact .trans j (.right (inside t s kt bt bs))

private theorem fix_iff_sat (inc : Sub (Meet I J) L) (st : (layout d I J).Strict M) :
    FixN d L (inducedRel d I J M) ↔ (layout d I J).Sat (Axis I J L) M := by
  constructor
  · rintro fix a b c ne ⟨⟨r, kr, cr⟩, ⟨s, ks, cs⟩⟩ p
    subst a
    subst b
    have j := lift_path d I J L M inc st c r s cr cs p
    have out := outside_of_context d I J L inc r s (cr.trans cs.symm)
    have m := ((fix r s).mp ⟨j, out⟩).2.resolve_left ne
    rw [cr] at m
    exact m
  · intro sat r s
    constructor
    · rintro ⟨j, out⟩
      have h := project_join d I J L M inc st j
      have eq := context_of_meet d I J L r s h.1 out
      refine ⟨eq, ?_⟩
      by_cases same : key d I J r = key d I J s
      · exact .inl same
      · exact .inr (sat _ _ _ same ⟨⟨r, rfl, rfl⟩, ⟨s, rfl, eq.symm⟩⟩
          (h.2 _ ((axisLaw I J L).1 _)))
    · intro h
      exact ⟨.left h, outside_of_context d I J L inc r s h.1⟩

-- For L = K the context block is empty, so its equality is universal.
private theorem fix_key (st : (layout d I J).Strict M) :
    FixN d (Meet I J) (inducedRel d I J M) ↔ (layout d I J).Sat AllRel M := by
  have empty : Axis (V := V) I J (Meet I J) = AllRel := by
    funext c e
    exact propext ⟨fun _ => trivial, fun _ i h => False.elim (i.property h)⟩
  rw [← empty]
  exact fix_iff_sat d I J _ M (fun _ h => h) st

end

-- The two fixed-point equations preserve the full context, including
-- coordinates outside both views. Only links between distinct keys need marks.
private theorem represent_rows (d : Table F D V) (I J : View F) (R : Bin D)
    (law : Law R) (fi : FixN d I R) (fj : FixN d J R) :
    ∃ M : Marks I J V, (layout d I J).Strict M ∧ R = inducedRel d I J M := by
  let k := key d I J
  let z := ctx d I J
  have keep : ∀ r s, R r s → z r = z s := by
    intro r s h
    funext i
    by_cases hi : I i.val
    · exact ((fj r s).mpr h).2 i.val (fun hj => i.property ⟨hi, hj⟩)
    · exact ((fi r s).mpr h).2 i.val hi
  let M : Marks I J V := fun a b c => a ≠ b ∧
    ∃ u v, k u = a ∧ k v = b ∧ z u = c ∧ z v = c ∧ R u v
  refine ⟨M, ?_, ?_⟩
  · rintro a b c ⟨ne, u, v, ku, kv, zu, zv, link⟩
    exact ⟨ne, ⟨⟨u, ku, zu⟩, ⟨v, kv, zv⟩⟩,
      ne.symm, v, u, kv, ku, zv, zu, law.2.1 u v link⟩
  · funext r s
    apply propext
    constructor
    · intro link
      have eq := keep r s link
      refine ⟨eq, ?_⟩
      by_cases same : k r = k s
      · exact .inl same
      · exact .inr ⟨same, r, s, rfl, rfl, rfl, eq.symm, link⟩
    · rintro ⟨eq, same | mark⟩
      · have h := row_unique same eq
        subst s
        exact law.1 _
      · obtain ⟨_, u, v, ku, kv, zu, zv, link⟩ := mark
        have hu : u = r := row_unique ku zu
        have hv : v = s := row_unique kv (zv.trans eq)
        subst u
        subst v
        exact link

theorem row_bridge (d : Table F D V) (I J : View F) : RowBridge d I J := by
  have left : Sub (Meet I J) I := fun _ h => h.1
  have right : Sub (Meet I J) J := fun _ h => h.2
  unfold RowBridge
  constructor
  · intro neg M st sx sy
    have fi := (fix_iff_sat d I J I M left st).mpr sx
    have fj := (fix_iff_sat d I J J M right st).mpr sy
    exact (fix_key d I J M st).mp (neg _ (inducedLaw d I J M st sx) fi fj)
  · intro transfer R law fi fj
    obtain ⟨M, st, eq⟩ := represent_rows d I J R law fi fj
    rw [eq] at fi fj ⊢
    have sx := (fix_iff_sat d I J I M left st).mp fi
    have sy := (fix_iff_sat d I J J M right st).mp fj
    exact (fix_key d I J M st).mpr (transfer M st sx sy)

end UF
