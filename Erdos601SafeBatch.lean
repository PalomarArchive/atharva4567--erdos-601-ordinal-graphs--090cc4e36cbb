module
public import Erdos601Overlap
public import Erdos601RequestClosure

@[expose] public section


namespace Erdos601.Schedule
open Cardinal Ordinal Set Expansion
open scoped Cardinal Ordinal
universe u

theorem safeBatch {V T : Type u} [LinearOrder V] [WellFoundedLT V]
    (p : V → List V) (last : ∀ x, (p x).getLast? = some x)
    {κ χ : Cardinal.{u}} (reg : χ.IsRegular) (unc : ℵ₀ < χ) (short : χ < κ)
    (S : Set T) (width : #S < χ)
    (Y : Set (Set V)) (few : #Y < χ) (req : ∀ R ∈ Y, Request κ R)
    (safe : Set V) (good : ∀ R ∈ Y, Meets safe R) :
    ∃ B : T → Set V,
      (⋃ s ∈ S, B s) ⊆ safe ∧ #(⋃ s ∈ S, B s) < κ ∧
      GraphIndependent (pathComparability p) (⋃ s ∈ S, B s) ∧
      (∀ s ∈ S, ∀ t ∈ S, s ≠ t → Disjoint (B s) (B t)) ∧
      ∀ R ∈ Y, ∀ s ∈ S, χ ≤ #(B s ∩ R : Set V) := by
  classical
  let D (r : Y) := safe ∩ r.val
  have room (r : Y) : χ ≤ #(D r) :=
    short.le.trans_eq (residualRequest (req _ r.property) (good _ r.property)).1.symm
  obtain ⟨v,inj,inside,anti⟩ := overlapBatch reg unc few width p last D room
  let B (t : T) := {x | ∃ a, v a = x ∧ a.1.2.val = t}
  have sub : (⋃ s ∈ S, B s) ⊆ range v := by
    intro x hx
    obtain ⟨s,_,a,eq,_⟩ := mem_iUnion₂.mp hx
    exact ⟨a,eq⟩
  refine ⟨B,sub.trans ?_,?_,fun _ _ hx hy => anti (sub hx) (sub hy),?_,?_⟩
  · rintro _ ⟨a,rfl⟩
    exact (inside a).1
  · have cap : #((Y × S) × Ix χ) ≤ χ := by
      simp only [Cardinal.mk_prod,Cardinal.lift_id,Ix,Cardinal.mk_ord_toType]
      exact (mul_le_mul' (Cardinal.mul_lt_of_lt unc.le few width).le le_rfl).trans
        (Cardinal.mul_eq_self unc.le).le
    exact (Cardinal.mk_le_mk_of_subset sub).trans_lt (Cardinal.mk_range_le.trans_lt
      (cap.trans_lt short))
  · intro s _ t _ ne
    apply disjoint_left.mpr
    rintro _ ⟨a,rfl,ea⟩ ⟨b,eq,eb⟩
    exact ne (ea.symm.trans ((congrArg (fun x : (Y × S) × Ix χ => x.1.2.val)
      (inj eq.symm)).trans eb))
  · intro R hr s hs
    let f (k : Ix χ) : (B s ∩ R : Set V) :=
      ⟨v ((⟨R,hr⟩,⟨s,hs⟩),k),⟨_,rfl,rfl⟩,(inside ((⟨R,hr⟩,⟨s,hs⟩),k)).2⟩
    have one : Function.Injective f := fun _ _ h =>
      congrArg Prod.snd (inj (congrArg Subtype.val h))
    exact (Cardinal.mk_ord_toType χ).symm.le.trans (Cardinal.mk_le_of_injective one)

end Erdos601.Schedule
#print axioms Erdos601.Schedule.safeBatch
