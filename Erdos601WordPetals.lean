module
public import Erdos601ParallelAntichains
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

abbrev K (κ : Cardinal.{u}) := κ.ord.ToType

private theorem core (reg : κ.IsRegular) (F : V → Set V)
    (A : Set V) (big : κ ≤ #A) (n : ℕ)
    (bd : ∀ x ∈ A, (F x).Finite ∧ (F x).ncard ≤ n) :
    ∃ R B : Set V, B ⊆ A ∧ κ ≤ #B ∧ (∀ x ∈ B, R ⊆ F x) ∧
      ∀ y ∉ R, #({x ∈ B | y ∈ F x} : Set V) < κ := by
  classical
  induction n using Nat.strong_induction_on generalizing F A with
  | h n ih =>
    by_cases ok : ∀ y, #({x ∈ A | y ∈ F x} : Set V) < κ
    · exact ⟨∅, A, Subset.rfl, big, fun _ _ => empty_subset _, fun y _ => ok y⟩
    push Not at ok
    obtain ⟨y,hy⟩ := ok
    let D := {x ∈ A | y ∈ F x}
    have pos : 0 < n := by
      obtain ⟨x,hx,hxy⟩ := Cardinal.mk_set_ne_zero_iff.mp
        ((Cardinal.aleph0_pos.trans_le reg.aleph0_le).trans_le hy).ne'
      exact (Set.ncard_pos (bd x hx).1 |>.mpr ⟨y,hxy⟩).trans_le (bd x hx).2
    have sm (x) (hx : x ∈ D) : (F x \ {y}).Finite ∧ (F x \ {y}).ncard ≤ n-1 := by
      refine ⟨(bd x hx.1).1.sdiff, ?_⟩
      rw [Set.ncard_sdiff_singleton_of_mem hx.2]
      exact Nat.sub_le_sub_right (bd x hx.1).2 _
    obtain ⟨R,B,sub,hb,inside,small⟩ := ih (n-1) (by omega) _ D hy sm
    refine ⟨insert y R,B,fun x hx => (sub hx).1,hb,?_,?_⟩
    · intro x hx z hz
      rcases hz with rfl|h
      · exact (sub hx).2
      · exact (inside x hx h).1
    · intro z hz
      simp only [mem_insert_iff,not_or] at hz
      exact (mk_le_mk_of_subset (show {x ∈ B | z ∈ F x} ⊆ {x ∈ B | z ∈ F x \ {y}} from fun x hx => ⟨hx.1,hx.2,hz.1⟩)).trans_lt (small z hz.2)

theorem selectPetals (reg : κ.IsRegular) (unc : ℵ₀ < κ) (cap : #J ≤ κ)
    (F : V → Set V) (fin : ∀ x, (F x).Finite) (self : ∀ x, x ∈ F x)
    (A : J → Set V) (big : ∀ j, κ ≤ #(A j)) :
    ∃ (R : J → Set V) (v : J → K κ → K κ → V),
      (∀ i c d, v i c d ∈ A i ∧ R i ⊆ F (v i c d) ∧ v i c d ∉ R i) ∧
      ∀ i c d j e f, v i c d ∈ F (v j e f) →
        (i,c,d) = (j,e,f) ∨ v i c d ∈ R j := by
  classical
  have prep (j : J) : ∃ R B : Set V, B ⊆ A j ∧ κ ≤ #B ∧
      (∀ x ∈ B, R ⊆ F x) ∧ ∀ y ∉ R, #({x ∈ B | y ∈ F x} : Set V) < κ := by
    let G (n : ULift.{u} ℕ) := {x ∈ A j | (F x).ncard ≤ n.down}
    have ex : ∃ n, κ ≤ #(G n) := by
      by_contra! h
      have small := (card_iUnion_lt_iff_forall_of_isRegular reg
        (show #(ULift.{u} ℕ) < κ by simpa using unc)).mpr h
      exact ((mk_le_mk_of_subset (show A j ⊆ ⋃ n, G n from
        fun x hx => mem_iUnion.mpr ⟨⟨(F x).ncard⟩,hx,le_rfl⟩)).trans_lt small).not_ge (big j)
    obtain ⟨n,hn⟩ := ex
    obtain ⟨R,B,sub,hb,s,t⟩ := core reg F _ hn n.down (fun x hx => ⟨fin x,hx.2⟩)
    exact ⟨R,B,fun x hx => (sub hx).1,hb,s,t⟩
  choose R B sub large inside rare using prep
  cases isEmpty_or_nonempty J with
  | inl _ => exact ⟨R,fun j => isEmptyElim j,fun j => isEmptyElim j,fun j => isEmptyElim j⟩
  | inr hJ =>
    have mk : #(K κ) = κ := mk_ord_toType _
    have eq : #(K κ) = #(J × K κ × K κ) := by
      simp only [mk_prod,Cardinal.lift_id,mk,Cardinal.mul_eq_self reg.aleph0_le,
        Cardinal.mul_eq_right reg.aleph0_le cap (Cardinal.mk_ne_zero J)]
    let e := (Cardinal.eq.mp eq).some
    let row (t : K κ) := (e t).1
    let P (t : K κ) (x : V) := F x \ R (row t)
    have fresh (t : K κ) (old : ∀ s : K κ, s < t → V) :
        ∃ x ∈ B (row t), x ∉ R (row t) ∧ ∀ s (h : s < t), Disjoint (P t x) (P s (old s h)) := by
      let j := row t
      have few : #(Iio t : Set (K κ)) < κ := by
        have oe : (Cardinal.mk (K κ)).ord = typeLT (K κ) := by rw [mk,Ordinal.type_toType]
        simpa only [mk] using Cardinal.mk_Iio_lt t oe
      let U := ⋃ s : Iio t, F (old s.val s.property)
      have su : #U < κ := (card_iUnion_lt_iff_forall_of_isRegular reg few).mpr
        (fun _ => (lt_aleph0_iff_set_finite.mpr (fin _)).trans unc)
      let T := U \ R j
      have st : #T < κ := (mk_le_mk_of_subset sdiff_subset).trans_lt su
      let bad := ⋃ y : T, {x ∈ B j | y.val ∈ F x}
      have sb : #bad < κ := (card_iUnion_lt_iff_forall_of_isRegular reg st).mpr
        (fun y => rare j _ y.property.2)
      obtain ⟨w,hw⟩ := mk_set_ne_zero_iff.mp ((aleph0_pos.trans_le unc.le).trans_le (large j)).ne'
      have sr : #(R j) < κ := (lt_aleph0_iff_set_finite.mpr
        ((fin w).subset (inside j w hw))).trans unc
      have low : #(bad ∪ R j : Set V) < κ := (mk_union_le _ _).trans_lt (add_lt_of_lt reg.aleph0_le sb sr)
      obtain ⟨x,hx,miss⟩ := not_subset.mp (show ¬ B j ⊆ bad ∪ R j from
        fun h => ((mk_le_mk_of_subset h).trans_lt low).not_ge (large j))
      refine ⟨x,hx,fun h => miss (.inr h),fun s h => disjoint_left.mpr ?_⟩
      intro y hy hz
      exact miss (.inl (mem_iUnion.mpr ⟨⟨y,mem_iUnion.mpr ⟨⟨s,h⟩,hz.1⟩,hy.2⟩,hx,hy.1⟩))
    let wf : WellFounded ((· < ·) : K κ → K κ → Prop) := wellFounded_lt
    let step (t : K κ) (old : ∀ s, s < t → V) := (fresh t old).choose
    let g := wf.fix (C := fun _ => V) step
    have spec (t : K κ) : g t ∈ B (row t) ∧ g t ∉ R (row t) ∧
        ∀ s, s < t → Disjoint (P t (g t)) (P s (g s)) := by
      have he : g t = step t (fun s _ => g s) := wf.fix_eq step t
      have h := (fresh t (fun s _ => g s)).choose_spec
      rw [he]
      exact h
    have props (a : J × K κ × K κ) : g (e.symm a) ∈ B a.1 ∧
        g (e.symm a) ∉ R a.1 := by
      simpa [row] using And.intro (spec (e.symm a)).1 (spec (e.symm a)).2.1
    refine ⟨R,fun i c d => g (e.symm (i,c,d)),?_,?_⟩
    · intro i c d
      have h := props (i,c,d)
      exact ⟨sub i h.1,inside i _ h.1,h.2⟩
    · intro i c d j a b mem
      let s := e.symm (i,c,d)
      let t := e.symm (j,a,b)
      by_cases h : s = t
      · exact .inl (e.symm.injective h)
      right
      by_contra hn
      have dis : Disjoint (P s (g s)) (P t (g t)) := by
        rcases lt_or_gt_of_ne h with l|l
        · exact ((spec t).2.2 s l).symm
        · exact (spec s).2.2 t l
      exact disjoint_left.mp dis (show g s ∈ P s (g s) from ⟨self _,(spec s).2.1⟩)
        ⟨mem,by simpa [row,t] using hn⟩

end Erdos601.Words
#print axioms Erdos601.Words.selectPetals

