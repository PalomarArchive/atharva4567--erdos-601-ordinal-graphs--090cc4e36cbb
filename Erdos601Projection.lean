module
public import Erdos601RegularSchedules

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal
open scoped Cardinal
universe u
variable {D : Type u} [LinearOrder D] [WellFoundedLT D]

def ClosedAt (F : D → D) (x : D) := ∀ y < x, F y < x

/-- Include zero, so the floor is total. -/
theorem floorExists (E : D → Prop)
    (limit : ∀ x, (∀ y < x, ∃ z, E z ∧ z ≤ x ∧ y < z) → E x) :
    ∃ p : D → D, ∀ x, p x ≤ x ∧ E (p x) ∧ ∀ y ≤ x, E y → y ≤ p x := by
  classical
  have one (x : D) : ∃ b, b ≤ x ∧ E b ∧ ∀ y ≤ x, E y → y ≤ b := by
    let U := {b : D | ∀ y ≤ x, E y → y ≤ b}
    have ne : U.Nonempty := ⟨x,fun _ h _ => h⟩
    let b := wellFounded_lt.min U ne
    have mem : b ∈ U := wellFounded_lt.min_mem U ne
    have le : b ≤ x := le_of_not_gt
      (wellFounded_lt.not_lt_min U (show x ∈ U from fun _ h _ => h))
    refine ⟨b,le,limit b ?_,mem⟩
    intro y hy
    by_contra! bad
    exact wellFounded_lt.not_lt_min U (show y ∈ U from
      fun z hz ez => bad z ez (mem z hz ez)) hy
  exact Classical.axiomOfChoice one

theorem projectData {τ : Cardinal.{u}} {X : D → Set D} {A : Set D} {d : D}
    (h : Projected τ X A d) (p : D → D) (mono : Monotone p) (le : ∀ x, p x ≤ x)
    (unb : ∀ y < d, ∃ x ∈ A, y < p x) :
    Projected τ (fun b => p '' X b) (p '' A) d := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact (le x).trans_lt (h.below x hx)
  · intro y hy
    obtain ⟨x,hx,lt⟩ := unb y hy
    exact ⟨p x,mem_image_of_mem _ hx,lt⟩
  · rw [Ordinal.cof_type, Order.le_cof_iff]
    intro S hs
    have pre (s : S) : ∃ x : A, p x.val = s.val.val := by
      obtain ⟨x,hx,eq⟩ := s.val.property
      exact ⟨⟨x,hx⟩,eq⟩
    choose f hf using pre
    have large : IsCofinal (range f) := by
      intro a
      obtain ⟨x,hx,lt⟩ := unb a.val (h.below _ a.property)
      obtain ⟨s,mem,up⟩ := hs ⟨p x,mem_image_of_mem _ hx⟩
      let t : S := ⟨s,mem⟩
      refine ⟨f t,mem_range_self t,?_⟩
      have cmp : a.val < p (f t).val := by rw [hf]; exact lt.trans_le up
      exact (cmp.trans_le (le _)).le
    have low := h.cofinality
    rw [Ordinal.cof_type] at low
    exact low.trans ((Order.cof_le large).trans Cardinal.mk_range_le)
  · rintro _ ⟨v,hv,rfl⟩
    let U := {x ∈ A | p v ≤ p x}
    have ne : U.Nonempty := ⟨v,hv,le_rfl⟩
    let w := wellFounded_lt.min U ne
    have hw : w ∈ U := wellFounded_lt.min_mem U ne
    obtain ⟨b,hb,eq⟩ := h.codes w hw.1
    refine ⟨b,hb,?_⟩
    rw [eq]
    ext z
    constructor
    · rintro ⟨x,⟨hx,lt⟩,rfl⟩
      exact ⟨mem_image_of_mem _ hx,lt_of_not_ge fun high =>
        wellFounded_lt.not_lt_min U (show x ∈ U from ⟨hx,high⟩) lt⟩
    · rintro ⟨⟨x,hx,rfl⟩,lt⟩
      exact ⟨x,⟨hx,lt_of_not_ge fun ge => lt.not_ge (hw.2.trans (mono ge))⟩,rfl⟩

/-- A single monotone floor guesses all unary closure requirements.
The stationary input asks only for accumulation, never for inclusion. -/
theorem projection {M J : Type u} [LinearOrder M] [WellFoundedLT M] [NoMaxOrder M]
    [Nonempty M] {A : J → Set D} {d : J → D}
    (small : ∀ z, ∀ f : A z → M, ∃ b, ∀ x, f x ≤ b)
    (cofinal : ∀ z, ∀ y < d z, ∃ x ∈ A z, y < x)
    (acc : ∀ F : M → D → D, ∃ z, ∀ y < d z, ∃ x < d z,
      y < x ∧ ∀ i, ClosedAt (F i) x) :
    ∃ p : D → D, Monotone p ∧ (∀ x, p x ≤ x) ∧
      ∀ G : D → D, ∃ z, (∀ y < d z, ∃ x ∈ A z, y < p x) ∧
        ∀ x ∈ A z, ClosedAt G (p x) := by
  classical
  by_contra! fail
  have counter (p : D → D) : ∃ G : D → D, Monotone p → (∀ x, p x ≤ x) →
      ∀ z, (∀ y < d z, ∃ x ∈ A z, y < p x) → ¬ ∀ x ∈ A z, ClosedAt G (p x) := by
    by_cases h : Monotone p ∧ ∀ x, p x ≤ x
    · obtain ⟨G,bad⟩ := fail p h.1 h.2
      refine ⟨G,fun _ _ z good all => ?_⟩
      obtain ⟨x,hx,no⟩ := bad z good
      exact no (all x hx)
    · exact ⟨id,fun m l => (h ⟨m,l⟩).elim⟩
  choose C hc using counter
  let E (i : M) (old : ∀ j, j < i → D → D) (x : D) :=
    ∀ j hj, ClosedAt (C (old j hj)) x
  have step (i : M) (old : ∀ j, j < i → D → D) :=
    floorExists (E i old) (by
      intro x high j hj y hy
      obtain ⟨z,ez,le,lt⟩ := high y hy
      exact (ez j hj y lt).trans_le le)
  choose f hf using step
  let P : M → D → D := wellFounded_lt.fix f
  have spec (i : M) (x : D) : P i x ≤ x ∧ (∀ j < i, ClosedAt (C (P j)) (P i x)) ∧
      ∀ y ≤ x, (∀ j < i, ClosedAt (C (P j)) y) → y ≤ P i x := by
    have eq : P i = f i (fun j _ => P j) := wellFounded_lt.fix_eq f i
    rw [eq]
    exact hf i (fun j _ => P j) x
  obtain ⟨z,hz⟩ := acc (fun j => C (P j))
  have stable (x : A z) : ∃ i, ∀ k, i ≤ k → P k x.val = P i x.val := by
    let R := range (fun j => P j x.val)
    have ne : R.Nonempty := range_nonempty _
    obtain ⟨i,hi⟩ := (show wellFounded_lt.min R ne ∈ R from wellFounded_lt.min_mem R ne)
    refine ⟨i,fun k le => le_antisymm ?_ ?_⟩
    · exact (spec i _).2.2 _ (spec k _).1 (fun j hj => (spec k _).2.1 j (hj.trans_le le))
    · change P i x.val = wellFounded_lt.min R ne at hi
      rw [hi]
      exact le_of_not_gt (wellFounded_lt.not_lt_min R (mem_range_self k))
  choose s hs using stable
  obtain ⟨i,hi⟩ := small z s
  have mono : Monotone (P i) := fun x y le =>
    (spec i y).2.2 _ ((spec i x).1.trans le) (spec i x).2.1
  apply hc (P i) mono (fun x => (spec i x).1) z
  · intro y hy
    obtain ⟨x,lt,gt,closed⟩ := hz y hy
    obtain ⟨a,ha,above⟩ := cofinal z x lt
    exact ⟨a,ha,gt.trans_le ((spec i a).2.2 x above.le (fun j _ => closed j))⟩
  · intro x hx
    obtain ⟨k,hk⟩ := exists_gt i
    let a : A z := ⟨x,hx⟩
    have eq : P i x = P k x := (hs a i (hi a)).trans (hs a k ((hi a).trans hk.le)).symm
    rw [eq]
    exact (spec k x).2.1 i hk

end Erdos601.Schedule
#print axioms Erdos601.Schedule.projectData
#print axioms Erdos601.Schedule.projection
