module
public import Erdos601PowerExpansion

@[expose] public section


namespace Erdos601.Expansion
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {V : Type u} [LinearOrder V] [WellFoundedLT V] {κ : Cardinal.{u}}

def Suffices (R : Set V) (C : Set (Set V)) : Prop :=
  ∀ A, (∀ B ∈ C, inheritedType B < inheritedType R → Meets A B) → Meets A R

theorem residualRequest {D R : Set V} (req : Request κ R)
    (same : inheritedType D = inheritedType R) : Request κ D := by
  obtain ⟨size,γ,full⟩ := req
  have eq := congrArg Ordinal.card same
  rw [inheritedType,inheritedType,Ordinal.card_type,Ordinal.card_type] at eq
  exact ⟨eq.trans size,γ,same.trans full⟩

/-- Expand every affordable nonterminal in its restored residual. New
requests need only lie in the common safe region. -/
theorem expandStage (unc : ℵ₀ < κ) (sing : ¬κ.IsRegular)
    {m : Cardinal.{u}} (inf : ℵ₀ ≤ m)
    (Y : Set (Set V)) (few : #Y ≤ m) (req : ∀ R ∈ Y, Request κ R)
    (safe : Set V) (full : ∀ R ∈ Y, Meets safe R) :
    ∃ C : Set (Set V), #C ≤ m ∧ (∀ B ∈ C, Request κ B ∧ B ⊆ safe) ∧
      ∀ R ∈ Y, κ.ord < inheritedType R → cost R ≤ m → Suffices R C := by
  classical
  let K := {R ∈ Y | κ.ord < inheritedType R ∧ cost R ≤ m}
  have one (r : K) : ∃ C : Set (Set V), #C ≤ m ∧
      (∀ B ∈ C, Request κ B ∧ B ⊆ safe) ∧ Suffices r.val C := by
    let R := r.val
    let D := safe ∩ R
    have eq : inheritedType D = inheritedType R := full R r.property.1
    have size : cost D ≤ m := by unfold cost; rw [eq]; exact r.property.2.2
    obtain ⟨_,C,fewC,inside,finish⟩ := expand unc sing D
      (residualRequest (req R r.property.1) eq) (r.property.2.1.trans_eq eq.symm)
    refine ⟨C,fewC.trans size,fun B h =>
      ⟨(inside B h).2.1,(inside B h).1.trans inter_subset_left⟩,?_⟩
    intro A good
    have hit := finish A (fun B h => good B h ((inside B h).2.2.trans_eq eq))
    exact le_antisymm (Ordinal.type_mono inter_subset_right)
      ((hit.trans eq).ge.trans (Ordinal.type_mono
        (inter_subset_inter_right A (show D ⊆ R from inter_subset_right))))
  choose C hC using one
  refine ⟨⋃ r, C r,?_,?_,?_⟩
  · have bound : #K ≤ m := (Cardinal.mk_le_mk_of_subset
      (show K ⊆ Y from fun _ h => h.1)).trans few
    exact (Cardinal.mk_iUnion_le C).trans ((mul_le_mul' bound
      (ciSup_le' (fun r => (hC r).1))).trans (Cardinal.mul_eq_self inf).le)
  · intro B hb
    obtain ⟨r,hr⟩ := mem_iUnion.mp hb
    exact (hC r).2.1 B hr
  · intro R hr big low A hit
    let r : K := ⟨R,hr,big,low⟩
    exact (hC r).2.2 A (fun B hb => hit B (mem_iUnion.mpr ⟨r,hb⟩))

/-- No bound on the ordinal height of the request system is needed. -/
theorem fullOfClosure (unc : ℵ₀ < κ) (sing : ¬κ.IsRegular)
    (Y : Set (Set V)) (req : ∀ R ∈ Y, Request κ R)
    (closed : ∀ R ∈ Y, κ.ord < inheritedType R → cost R < κ → Suffices R Y)
    (A : Set V) (terminal : ∀ R ∈ Y, inheritedType R = κ.ord → κ ≤ #(A ∩ R : Set V)) :
    ∀ R ∈ Y, Meets A R := by
  have all (ξ : Ordinal.{u}) : ∀ R ∈ Y, inheritedType R = ξ → Meets A R := by
    induction ξ using (wellFounded_lt (α := Ordinal.{u})).induction with
    | h ξ ih =>
      intro R hr eq
      have low : κ.ord ≤ inheritedType R := Cardinal.ord_le.mpr (by
        rw [inheritedType,Ordinal.card_type]; exact (req R hr).1.ge)
      rcases low.eq_or_lt with same | big
      · refine le_antisymm (Ordinal.type_mono inter_subset_right) ?_
        exact same.ge.trans (Cardinal.ord_le.mpr (by
          rw [inheritedType,Ordinal.card_type]; exact terminal R hr same.symm))
      · exact closed R hr big (expand unc sing R (req R hr) big).1 A
          (fun B hb lt => ih _ (lt.trans_eq eq) B hb rfl)
  exact fun R hr => all _ R hr rfl

end Erdos601.Expansion
#print axioms Erdos601.Expansion.expandStage
#print axioms Erdos601.Expansion.fullOfClosure
