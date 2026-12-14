module
public import Erdos601StationarySchedules

@[expose] public section


namespace Erdos601.Schedule
open Set Cardinal Ordinal
open scoped Cardinal
universe u

abbrev Ix (c : Cardinal.{u}) := c.ord.ToType

theorem shortIndex {c : Cardinal.{u}} (a : Ix c) : #(Iio a) < c := by
  have less := Cardinal.mk_Iio_lt a (by rw [Cardinal.mk_ord_toType,Ordinal.type_toType])
  rwa [Cardinal.mk_ord_toType] at less

theorem boundPair {c : Cardinal.{u}} (reg : c.IsRegular) {X Y : Type u}
    (sx : #X < c) (sy : #Y < c) (f : X → Y → Ix c) :
    ∃ b, ∀ x y, f x y ≤ b := by
  choose g hg using fun x => boundOfRegular reg sy (f x)
  obtain ⟨b,hb⟩ := boundOfRegular reg sx g
  exact ⟨b, fun x y => (hg x y).trans (hb x)⟩

/-- A cut supporting binary closure and bounds for any short family below it. -/
structure Cut {D : Type u} [LinearOrder D] (c : Cardinal.{u}) (d : D) : Prop where
  room : ∀ (T : Type u), #T < c → ∀ f : T → D, (∀ t, f t < d) →
    ∃ b < d, ∀ t, f t < b

theorem closedCut {c L : Cardinal.{u}} (reg : c.IsRegular) (large : L.IsRegular)
    (gap : c < L) (F : Ix L → Ix L → Ix L) :
    ∃ d : Ix L, Cut c d ∧ ∀ x < d, ∀ y < d, F x y < d := by
  classical
  let : NoMaxOrder (Ix L) := Cardinal.noMaxOrder large.aleph0_le
  let : NoMaxOrder (Ix c) := Cardinal.noMaxOrder reg.aleph0_le
  have step (i : Ix c) (old : ∀ j, j < i → Ix L) :
      ∃ b : Ix L, (∀ j hj, old j hj < b) ∧
        ∀ j hj, ∀ x < old j hj, ∀ y < old j hj, F x y < b := by
    obtain ⟨a,ha⟩ := boundOfRegular large ((shortIndex i).trans gap)
      (fun j : Iio i => old j.val j.property)
    obtain ⟨v,hv⟩ := boundPair large (shortIndex a) (shortIndex a)
      (fun x y => F x.val y.val)
    obtain ⟨b,hb⟩ := exists_gt (max a v)
    refine ⟨b,fun j hj => (ha ⟨j,hj⟩).trans_lt ((le_max_left _ _).trans_lt hb),?_⟩
    intro j hj x hx y hy
    exact (hv ⟨x,hx.trans_le (ha ⟨j,hj⟩)⟩ ⟨y,hy.trans_le (ha ⟨j,hj⟩)⟩).trans_lt
      ((le_max_right _ _).trans_lt hb)
  choose pick hp using step
  let s : Ix c → Ix L := wellFounded_lt.fix pick
  have spec (i : Ix c) : (∀ j < i, s j < s i) ∧
      ∀ j < i, ∀ x < s j, ∀ y < s j, F x y < s i := by
    have eq : s i = pick i (fun j _ => s j) := wellFounded_lt.fix_eq pick i
    rw [eq]
    exact hp i (fun j _ => s j)
  have mono : StrictMono s := fun j i lt => (spec i).1 j lt
  let U := {x : Ix L | ∀ j, s j ≤ x}
  have ne : U.Nonempty := boundOfRegular large ((mk_ord_toType c).trans_lt gap) s
  let d := wellFounded_lt.min U ne
  have top : d ∈ U := wellFounded_lt.min_mem U ne
  have below (i : Ix c) : s i < d := by
    obtain ⟨k,hk⟩ := exists_gt i
    exact (mono hk).trans_le (top k)
  have cofinal (x : Ix L) (lt : x < d) : ∃ i, x < s i := by
    by_contra! h
    exact wellFounded_lt.not_lt_min U (show x ∈ U from h) lt
  refine ⟨d,⟨?_⟩,?_⟩
  · intro T small f low
    choose idx hi using fun t => cofinal _ (low t)
    obtain ⟨k,hk⟩ := boundOfRegular reg small idx
    exact ⟨s k,below k,fun t => (hi t).trans_le (mono.monotone (hk t))⟩
  · intro x hx y hy
    obtain ⟨j,hj⟩ := cofinal _ (max_lt hx hy)
    obtain ⟨k,hk⟩ := exists_gt j
    exact ((spec k).2 j hk x ((le_max_left _ _).trans_lt hj)
      y ((le_max_right _ _).trans_lt hj)).trans (below k)

end Erdos601.Schedule
#print axioms Erdos601.Schedule.closedCut
