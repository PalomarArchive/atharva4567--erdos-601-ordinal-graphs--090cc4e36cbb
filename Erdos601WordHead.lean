module
public import Erdos601Remainder
public import Mathlib.SetTheory.Cardinal.Regular

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

theorem headPart {a b : Ordinal.{u}} (part : Partition (a+b))
    (room : ∀ x < a, x+b < a) : Partition a := by
  let e : a.ToType ↪o (a+b).ToType := OrderEmbedding.ofStrictMono
    (fun i => Ordinal.ToType.mk ⟨(i : Ordinal), (show (i : Ordinal) < a from i.toOrd.property).trans_le le_self_add⟩)
    (fun _ _ lt => Ordinal.ToType.mk.strictMono (Ordinal.ToType.mk.symm.strictMono lt))
  have stay (F : (a+b).ToType → (a+b).ToType) (mono : StrictMono F) (i : a.ToType) :
      ∃ j, e j = F (e i) := by
    have val (j : a.ToType) : (e j : Ordinal) = (j : Ordinal) := by
      change (Ordinal.ToType.mk (o := a+b) ⟨(j : Ordinal),_⟩ : (a+b).ToType).toOrd.val = _
      simp
    by_cases h : (F (e i) : Ordinal) < a
    · refine ⟨Ordinal.ToType.mk ⟨(F (e i) : Ordinal),h⟩,Ordinal.ToType.mk.symm.injective (Subtype.ext ?_)⟩
      change (e _ : Ordinal) = _
      rw [val]
      simp
    let g (t : Iic b) : (a+b).ToType := Ordinal.ToType.mk
      ⟨(i : Ordinal) + t.val, ((add_le_add_right (show t.val ≤ b from t.property) (i : Ordinal)).trans_lt
        (room _ i.toOrd.property)).trans_le le_self_add⟩
    have vg (t : Iic b) : (g t : Ordinal) = (i : Ordinal) + t.val := by simp [g]
    have low (t : Iic b) : a ≤ (F (g t) : Ordinal) := by
      apply (le_of_not_gt h).trans
      apply Ordinal.ToType.mk.symm.monotone
      apply mono.monotone
      apply Ordinal.ToType.mk.symm.le_iff_le.mp
      change (e i : Ordinal) ≤ (g t : Ordinal)
      rw [vg,val]
      exact le_self_add
    have bound (t : Iic b) : (F (g t) : Ordinal) - a < b :=
      (Ordinal.sub_lt_of_le (low t)).mpr (F (g t)).toOrd.property
    let u (t : Iic b) : Iic b := ⟨_,(bound t).le⟩
    have strict : StrictMono u := by
      intro x y lt
      change (F (g x) : Ordinal) - a < (F (g y) : Ordinal) - a
      rw [← add_lt_add_iff_left a,Ordinal.add_sub_cancel_of_le (low x),
        Ordinal.add_sub_cancel_of_le (low y)]
      apply Ordinal.ToType.mk.symm.strictMono
      apply mono
      apply Ordinal.ToType.mk.symm.lt_iff_lt.mp
      change (g x : Ordinal) < (g y : Ordinal)
      rw [vg,vg,add_lt_add_iff_left]
      exact lt
    exact False.elim ((bound ⟨b,mem_Iic.mpr le_rfl⟩).not_ge (strict.le_apply (x := ⟨b,mem_Iic.mpr le_rfl⟩)))
  classical
  intro G rayless
  let H : SimpleGraph (a+b).ToType :=
    { Adj := fun x y => ∃ i j, e i = x ∧ e j = y ∧ G.Adj i j
      symm := by
        constructor
        rintro x y ⟨i,j,h,k,edge⟩
        exact ⟨j,i,k,h,edge.symm⟩
      loopless := by
        constructor
        rintro x ⟨i,j,h,k,edge⟩
        exact edge.ne (e.injective (h.trans k.symm)) }
  have no : Rayless H := by
    rintro ⟨v,inj,step⟩
    have inside (n : ℕ) : ∃ i, e i = v n := by
      obtain ⟨i,_,eq,_,_⟩ := step n
      exact ⟨i,eq⟩
    choose w hw using inside
    apply rayless
    refine ⟨w,fun i j eq => inj ((hw i).symm.trans ((congrArg e eq).trans (hw j))),?_⟩
    intro n
    obtain ⟨i,j,h,k,edge⟩ := step n
    rwa [e.injective ((hw n).trans h.symm),e.injective ((hw (n+1)).trans k.symm)]
  obtain ⟨A,ind,full⟩ := part H no
  let f : (a+b).ToType ≃o A := OrderIso.ofRelIsoLT
    (Ordinal.type_eq.mp ((Ordinal.type_toType (a+b)).trans full.symm)).some
  have mono : StrictMono (fun x => (f x).val) := fun _ _ h => f.strictMono h
  choose g hg using stay _ mono
  have gm : StrictMono g := by
    intro i j lt
    rw [← e.lt_iff_lt, hg, hg]
    exact mono (e.strictMono lt)
  refine ⟨range g,?_,le_antisymm ?_ ?_⟩
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩ edge
    exact ind (f (e i)).property (f (e j)).property ⟨_,_,hg i,hg j,edge⟩
  · exact (OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq (Ordinal.type_toType a)
  · let h : a.ToType → range g := fun i => ⟨g i,mem_range_self i⟩
    have hm : StrictMono h := fun _ _ lt => gm lt
    exact (Ordinal.type_toType a).symm.le.trans
      (OrderEmbedding.ofStrictMono h hm).ltEmbedding.ordinal_type_le


theorem multiplePart {b t : Ordinal.{u}} (inf : ℵ₀ ≤ κ) (small : t < κ.ord)
    (h : Partition (κ.ord * b + t)) : Partition (κ.ord * b) := by
  apply headPart h
  intro x hx
  have pos := (Cardinal.ord_pos.mpr (aleph0_pos.trans_le inf)).ne'
  have d := (Ordinal.lt_mul_iff_div_lt pos).mp hx
  have lt : x % κ.ord + t < κ.ord := by
    apply Cardinal.lt_ord.mpr
    rw [Ordinal.card_add]
    exact Cardinal.add_lt_of_lt inf (Cardinal.lt_ord.mp (Ordinal.mod_lt x pos))
      (Cardinal.lt_ord.mp small)
  apply lt_of_lt_of_le _ (mul_le_mul_right (Order.succ_le_of_lt d) κ.ord)
  rw [Ordinal.mul_succ]
  have e := (add_lt_add_iff_left (κ.ord * (x / κ.ord))).mpr lt
  rwa [← add_assoc,Ordinal.div_add_mod] at e
end Erdos601.Words
#print axioms Erdos601.Words.multiplePart
