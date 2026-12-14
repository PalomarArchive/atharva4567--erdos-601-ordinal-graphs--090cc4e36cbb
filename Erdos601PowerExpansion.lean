module
public import Erdos601NullCovering
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section


namespace Erdos601.Expansion
open Cardinal Ordinal Set
open scoped Cardinal Ordinal
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V]

def Request (κ : Cardinal.{u}) (R : Set V) : Prop :=
  #R = κ ∧ ∃ γ : Ordinal.{u}, inheritedType R = ω ^ γ

def Meets (A R : Set V) := inheritedType (A ∩ R) = inheritedType R

theorem liftSubset (R : Set V) (B : Set R) :
    inheritedType (Subtype.val '' B : Set V) = inheritedType B := by
  let f : B → (Subtype.val '' B : Set V) := fun x => ⟨x.val.val,x.val,x.property,rfl⟩
  have mono : StrictMono f := fun _ _ lt => lt
  have onto : Function.Surjective f := by
    rintro ⟨_,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  let e : B ≃o (Subtype.val '' B : Set V) :=
    { toEquiv := Equiv.ofBijective f ⟨mono.injective,onto⟩
      map_rel_iff' := Iff.rfl }
  exact e.ordinalType_congr.symm

theorem requestOfBlock {κ : Cardinal.{u}} {R : Set V} (card : #R = κ)
    {B : Set V} (sub : B ⊆ R) {γ : Ordinal.{u}}
    (typeB : inheritedType B = ω ^ γ) (lower : κ.ord ≤ ω ^ γ) : Request κ B := by
  refine ⟨le_antisymm ((Cardinal.mk_le_mk_of_subset sub).trans_eq card) ?_,γ,typeB⟩
  have h := Ordinal.card_le_card lower
  rw [Cardinal.card_ord,← typeB,inheritedType,Ordinal.card_type] at h
  exact h

noncomputable def cost (R : Set V) : Cardinal.{u} :=
  max ℵ₀ (Ordinal.log ω (inheritedType R)).cof

/-- One expansion, with no bookkeeping across stages. The limit case can
use overlapping initial segments, provided terminal requests may overlap. -/
theorem expand {κ : Cardinal.{u}} (unc : ℵ₀ < κ) (sing : ¬κ.IsRegular)
    (R : Set V) (req : Request κ R) (big : κ.ord < inheritedType R) :
    cost R < κ ∧ ∃ C : Set (Set V), #C ≤ cost R ∧
      (∀ B ∈ C, B ⊆ R ∧ Request κ B ∧ inheritedType B < inheritedType R) ∧
      ∀ A : Set V, (∀ B ∈ C, Meets A B) → Meets A R := by
  classical
  obtain ⟨card,γ,full⟩ := req
  unfold cost
  rw [full,Ordinal.log_opow Ordinal.one_lt_omega0]
  rw [full] at big
  have cardPow : (ω ^ γ).card = κ := by rw [← full,inheritedType,Ordinal.card_type,card]
  rcases Order.isMin_or_mem_range_succ_or_isSuccLimit γ with zero | ⟨η,rfl⟩ | lim
  · rw [show γ = 0 from zero.eq_bot,Ordinal.opow_zero,Ordinal.card_one] at cardPow
    exact ((Cardinal.one_lt_aleph0.trans unc).ne cardPow).elim
  · have lower : κ.ord ≤ ω ^ η := by
      by_contra! lt
      have small := Cardinal.lt_ord.mp lt
      rw [Order.succ_eq_add_one,Ordinal.opow_add_one,Ordinal.card_mul,Ordinal.card_omega0] at cardPow
      exact (Cardinal.mul_lt_of_lt unc.le small unc).ne cardPow
    obtain ⟨B,hB,sep⟩ := successor_blocks (V := R) η full
    let T (n : ℕ) := (Subtype.val '' B n : Set V)
    have typeT (n : ℕ) : inheritedType (T n) = ω ^ η :=
      (liftSubset R (B n)).trans (hB n)
    have sub (n : ℕ) : T n ⊆ R := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have hc : (Order.succ η).cof = 1 := by rw [Order.succ_eq_add_one,Ordinal.cof_add_one]
    rw [hc, max_eq_left Cardinal.one_lt_aleph0.le]
    refine ⟨unc,range T,?_,?_,?_⟩
    · have h := Cardinal.mk_range_le_lift (f := T)
      simp only [Cardinal.lift_uzero,Cardinal.mk_nat,Cardinal.lift_aleph0] at h
      exact h
    · rintro _ ⟨n,rfl⟩
      refine ⟨sub n,requestOfBlock card (sub n) (typeT n) lower,?_⟩
      rw [typeT]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (Order.lt_succ η)
    · intro A hit
      unfold Meets
      rw [full]
      apply fullType_of_cofinal_successor_blocks η _ (fun n => A ∩ T n)
        (fun n => inter_subset_inter_right A (sub n)) _
        ((Ordinal.type_mono inter_subset_right).trans_eq full)
      · intro n
        exact ⟨n,le_rfl,((hit _ (mem_range_self n)).trans (typeT n)).ge⟩
      · rintro i j lt _ ⟨_,x,hx,rfl⟩ _ ⟨_,y,hy,rfl⟩
        exact sep i j lt x hx y hy
  · have less : γ.cof < κ := by
      have le := Ordinal.cof_le_card γ
      rw [Ordinal.card_omega0_opow lim.ne_bot] at cardPow
      refine lt_of_le_of_ne (le.trans ((le_max_right _ _).trans_eq cardPow)) ?_
      exact fun eq => sing (eq ▸ Cardinal.isRegular_cof lim)
    obtain ⟨U,cof,ty⟩ := Ordinal.exists_ord_cof_eq γ.ToType
    obtain ⟨⟨a,ha⟩,high⟩ := Ordinal.lt_iSup_iff.mp
      (big.trans_eq (Ordinal.opow_limit Ordinal.omega0_ne_zero lim))
    let t (i : U) := max a (i.val : Ordinal)
    have prior (i : U) : t i < γ := max_lt ha i.val.toOrd.property
    let B (i : U) := ordinalBlock R 0 (ω ^ t i)
    let T (i : U) := (Subtype.val '' B i : Set V)
    have sub (i : U) : T i ⊆ R := by rintro _ ⟨x,_,rfl⟩; exact x.property
    have typeT (i : U) : inheritedType (T i) = ω ^ t i := by
      apply (liftSubset R (B i)).trans
      apply ordinalBlock_type
      rw [zero_add]
      exact (Ordinal.opow_le_opow_right Ordinal.omega0_pos (prior i).le).trans_eq full.symm
    have cardU : #U = γ.cof := by
      rw [← Ordinal.card_type ((· < ·) : U → U → Prop),ty,Cardinal.card_ord,Ordinal.cof_toType]
    refine ⟨max_lt unc less,range T,Cardinal.mk_range_le.trans
      (cardU.le.trans (le_max_right _ _)),?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      refine ⟨sub i,requestOfBlock card (sub i) (typeT i)
        (high.le.trans (Ordinal.opow_le_opow_right Ordinal.omega0_pos (le_max_left _ _))),?_⟩
      rw [typeT]
      exact (Ordinal.isNormal_opow Ordinal.one_lt_omega0).strictMono (prior i)
    · intro A hit
      unfold Meets
      refine le_antisymm (Ordinal.type_mono inter_subset_right) ?_
      rw [full]
      apply (Ordinal.opow_le_of_isSuccLimit Ordinal.omega0_ne_zero lim).2
      intro η hη
      let x : γ.ToType := Ordinal.ToType.mk ⟨η,hη⟩
      obtain ⟨z,hz,le⟩ := cof x
      let i : U := ⟨z,hz⟩
      have idx : η ≤ (z : Ordinal) := by
        have eq : (x : Ordinal) = η := by simp [x]
        exact eq.symm.le.trans (Ordinal.ToType.mk.symm.monotone le)
      have bound : η ≤ t i := idx.trans (le_max_right _ _)
      refine (Ordinal.opow_le_opow_right Ordinal.omega0_pos bound).trans ?_
      rw [← typeT i,← (show inheritedType (A ∩ T i) = inheritedType (T i)
        from hit _ (mem_range_self i))]
      exact Ordinal.type_mono (inter_subset_inter_right A (sub i))

end Erdos601.Expansion
#print axioms Erdos601.Expansion.expand
