module
public import Erdos601WordEncode

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

theorem compress (reg : κ.IsRegular) (unc : ℵ₀ < κ) (cap : #J ≤ κ)
    (A : J → Set V) (big : ∀ i, κ ≤ #(A i))
    (p : V → List V) (inj : Function.Injective p) (no : Rayless (pathComparability p)) :
    ∃ (w : J → Word κ) (v : J → K κ → K κ → V), Function.Injective w ∧
      (∀ i c a, v i c a ∈ A i) ∧
      (∀ i c, Function.Injective (v i c)) ∧
      ∀ ⦃i c a j e b⦄, PathAncestor p (v i c a) (v j e b) → Exit (w i) c (w j) := by
  classical
  let F (y : V) := {x | p x <+: p y}
  have fin (y) : (F y).Finite := by
    apply Set.Finite.of_finite_image (f := fun x => (p x).length)
    · exact (finite_Iic (p y).length).subset (by
        rintro _ ⟨x,hx,rfl⟩
        exact List.IsPrefix.length_le hx)
    · intro x hx z hz eq
      change (p x).length = (p z).length at eq
      change p x <+: p y at hx
      change p z <+: p y at hz
      rw [List.prefix_iff_eq_take] at hx hz
      exact inj (hx.trans ((congrArg (fun n => (p y).take n) eq).trans hz.symm))
  obtain ⟨R,v,info,sep⟩ := selectPetals reg unc cap F fin (fun _ => List.prefix_refl _) A big
  let E (i : J) (c : K κ) (j : J) := ∃ a, v i c a ∈ R j
  have hit {i c a j e b} (h : PathAncestor p (v i c a) (v j e b)) : E i c j := by
    rcases sep i c a j e b h.1 with eq|mem
    · simp only [Prod.mk.injEq] at eq
      rcases eq with ⟨rfl,rfl,rfl⟩
      exact False.elim (h.2 rfl)
    exact ⟨a,mem⟩
  have pos := aleph0_pos.trans unc
  let z : K κ := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr pos⟩
  have below {i c a j} (h : v i c a ∈ R j) (e b : K κ) :
      PathAncestor p (v i c a) (v j e b) :=
    ⟨(info j e b).2.1 h,fun eq => (info j e b).2.2 (eq ▸ h)⟩
  have unique {i c a j e b} (eq : v i c a = v j e b) : (i,c,a) = (j,e,b) := by
    have mem : v i c a ∈ F (v j e b) := by rw [eq]; exact List.prefix_refl _
    exact (sep i c a j e b mem).resolve_right (fun h => (info j e b).2.2 (eq ▸ h))
  let D (i : J) := range (fun q : K κ × K κ => (p (v i q.1 q.2)).length)
  have mn (i : J) := (wellFounded_lt (α := ℕ)).has_min (D i) ⟨_,(z,z),rfl⟩
  choose d hd using mn
  have deep ⦃i c j⦄ (h : E i c j) : d i < d j := by
    obtain ⟨a,h⟩ := h
    obtain ⟨⟨e,b⟩,eq⟩ := (hd j).1
    rw [← eq]
    exact (le_of_not_gt ((hd i).2 _ (show (p (v i c a)).length ∈ D i from
      ⟨(c,a),rfl⟩))).trans_lt ((below h e b).length_lt inj)
  have lin ⦃i c j e k⦄ (x : E i c k) (y : E j e k) :
      (i = j ∧ c = e) ∨ E i c j ∨ E j e i := by
    obtain ⟨a,h⟩ := x
    obtain ⟨b,g⟩ := y
    rcases PathAncestor.predecessor_comparable (below h z z) (below g z z) with eq|u|u
    · have he := unique eq
      simp only [Prod.mk.injEq] at he
      exact .inl ⟨he.1,he.2.1⟩
    · exact .inr (.inl (hit u))
    · exact .inr (.inr (hit u))
  have wf : WellFounded (fun j i => ∃ c, E i c j) := by
    rw [wellFounded_iff_isEmpty_descending_chain]
    refine ⟨fun ⟨f,hf⟩ => ?_⟩
    change ∀ n, ∃ c a, v (f n) c a ∈ R (f (n+1)) at hf
    choose c a mem using hf
    let g (n : ℕ) := v (f n) (c n) (a n)
    have step (n : ℕ) : PathAncestor p (g n) (g (n+1)) := below (mem n) _ _
    have mono : StrictMono (fun n => (p (g n)).length) :=
      strictMono_nat_of_lt_succ (fun n => (step n).length_lt inj)
    exact no ⟨g,fun i j eq => mono.injective (congrArg (fun x => (p x).length) eq),
      fun n => .inl (step n)⟩
  obtain ⟨w,iw,code⟩ := encode pos cap E d deep lin wf
  exact ⟨w,v,iw,fun i c a => (info i c a).1,
    fun _ _ _ _ eq => congrArg (fun q => q.2.2) (unique eq),
    fun _ _ _ _ _ _ h => code (hit h)⟩

end Erdos601.Words
#print axioms Erdos601.Words.compress
