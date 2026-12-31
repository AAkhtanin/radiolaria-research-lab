import Init

namespace UF

/-- A linear time order with a distinguished origin and no endpoints. -/
structure Clock (T : Type) where
  le : T → T → Prop
  total : ∀ s t, le s t ∨ le t s
  antisymm : ∀ s t, le s t → le t s → s = t
  trans : ∀ s t z, le s t → le t z → le s z
  refl : ∀ t, le t t
  zero : T
  past : ∀ t, ∃ s, ¬ le t s
  future : ∀ t, ∃ s, ¬ le s t

variable {D T : Type}

def Law (R : D → D → Prop) : Prop :=
  (∀ x, R x x) ∧ (∀ x y, R x y → R y x) ∧
  (∀ x y z, R x y → R y z → R x z)

def Dia : D → D → Prop := fun x y => x = y

def AllRel : D → D → Prop := fun _ _ => True

/-- The left interval is (s,t]. A covering list suffices for finite range. -/
def Admissible (c : Clock T) (f : T → D → D → Prop) : Prop :=
  (∀ t, Law (f t)) ∧
  (∀ s t, c.le s t → ∀ x y, f s x y → f t x y) ∧
  (∀ t, ∃ s, ¬ c.le t s ∧ ∀ z, ¬ c.le z s → c.le z t → f z = f t) ∧
  (∃ l : List (D → D → Prop), ∀ t, f t ∈ l) ∧
  (∃ t, f t = Dia) ∧ (∃ t, f t = AllRel)

def Holds (c : Clock T) (pos neg : (D → D → Prop) → Prop)
    (f : T → D → D → Prop) : Prop :=
  ∀ t, (¬ c.le t c.zero → pos (f t)) ∧ (c.le t c.zero → neg (f t))

open Classical in
private noncomputable def curve (c : Clock T) (a b : T) (R : D → D → Prop)
    (t : T) : D → D → Prop :=
  if c.le t a then Dia else if c.le t b then R else AllRel

private theorem curve_admissible (c : Clock T) (a b : T) (hab : c.le a b)
    (R : D → D → Prop) (hR : Law R) : Admissible c (curve c a b R) := by
  have hDia : Law (Dia (D := D)) :=
    ⟨fun _ => rfl, fun _ _ h => Eq.symm h, fun _ _ _ h k => Eq.trans h k⟩
  have hAll : Law (AllRel (D := D)) :=
    ⟨fun _ => trivial, fun _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  have law : ∀ t, Law (curve c a b R t) := by
    intro t
    unfold curve
    split
    · exact hDia
    · split
      · exact hR
      · exact hAll
  refine ⟨law, ?_, ?_, ⟨[Dia, R, AllRel], ?_⟩, ⟨a, ?_⟩, ?_⟩
  · intro s t hst x y h
    by_cases hs : c.le s a
    · have he : x = y := by simpa [curve, hs, Dia] using h
      exact he ▸ (law t).1 x
    have ht : ¬ c.le t a := fun hta => hs (c.trans s t a hst hta)
    by_cases htb : c.le t b
    · simpa [curve, hs, ht, htb, c.trans s t b hst htb] using h
    · simp [curve, ht, htb, AllRel]
  · intro t
    by_cases ha : c.le t a
    · obtain ⟨s, hs⟩ := c.past t
      refine ⟨s, hs, fun z _ hzt => ?_⟩
      simp [curve, ha, c.trans z t a hzt ha]
    by_cases hb : c.le t b
    · refine ⟨a, ha, fun z hza hzt => ?_⟩
      simp [curve, ha, hb, hza, c.trans z t b hzt hb]
    · refine ⟨b, hb, fun z hzb _ => ?_⟩
      have hza : ¬ c.le z a := fun h => hzb (c.trans z a b h hab)
      simp [curve, ha, hb, hza, hzb]
  · intro t
    unfold curve
    split
    · simp
    · split <;> simp
  · simp [curve, c.refl]
  · obtain ⟨t, ht⟩ := c.future b
    have ha : ¬ c.le t a := fun h => ht (c.trans t a b h hab)
    exact ⟨t, by simp [curve, ha, ht]⟩

private theorem curve_holds (c : Clock T) (a b : T) (ha : c.le a c.zero)
    (hb : c.le c.zero b) (R : D → D → Prop) (pos neg : (D → D → Prop) → Prop)
    (hp : pos AllRel) (hn : neg Dia)
    (hpR : ¬ c.le b c.zero → pos R) (hnR : ¬ c.le c.zero a → neg R) :
    Holds c pos neg (curve c a b R) := by
  intro t
  constructor
  · intro ht
    have hta : ¬ c.le t a := fun h => ht (c.trans t a c.zero h ha)
    by_cases htb : c.le t b
    · simpa [curve, hta, htb] using hpR (fun h => ht (c.trans t b c.zero htb h))
    · simpa [curve, hta, htb] using hp
  · intro ht
    by_cases hta : c.le t a
    · simpa [curve, hta] using hn
    · simpa [curve, hta, c.trans t c.zero b ht hb] using
        hnR (fun h => hta (c.trans t c.zero a ht h))

/-- Put R on (0,b] or on (a,0] to test the two implications separately. -/
theorem path_iff_pointwise (c : Clock T) (p q r u v w : (D → D → Prop) → Prop)
    (hp : p AllRel) (hq : q AllRel) (hu : u Dia) (hv : v Dia) :
    (∀ f : T → D → D → Prop,
      Admissible c f → Holds c p u f → Holds c q v f → Holds c r w f) ↔
    ((∀ R, Law R → p R → q R → r R) ∧ (∀ R, Law R → u R → v R → w R)) := by
  constructor
  · intro h
    have hz := c.refl c.zero
    constructor
    · intro R hR hpr hqr
      obtain ⟨b, hb⟩ := c.future c.zero
      have hzb := (c.total c.zero b).resolve_right hb
      have hx := h _ (curve_admissible c c.zero b hzb R hR)
        (curve_holds c c.zero b hz hzb R p u hp hu (fun _ => hpr) (fun k => (k hz).elim))
        (curve_holds c c.zero b hz hzb R q v hq hv (fun _ => hqr) (fun k => (k hz).elim))
      simpa [curve, hb, c.refl] using (hx b).1 hb
    · intro R hR hur hvr
      obtain ⟨a, ha⟩ := c.past c.zero
      have haz := (c.total a c.zero).resolve_right ha
      have hx := h _ (curve_admissible c a c.zero haz R hR)
        (curve_holds c a c.zero haz hz R p u hp hu (fun k => (k hz).elim) (fun _ => hur))
        (curve_holds c a c.zero haz hz R q v hq hv (fun k => (k hz).elim) (fun _ => hvr))
      simpa [curve, ha, hz] using (hx c.zero).2 hz
  · intro h f hf hpu hqv t
    exact ⟨fun ht => h.1 (f t) (hf.1 t) ((hpu t).1 ht) ((hqv t).1 ht),
           fun ht => h.2 (f t) (hf.1 t) ((hpu t).2 ht) ((hqv t).2 ht)⟩

end UF
