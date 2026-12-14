module
public import Erdos601WordTest
public import Mathlib.Order.WellFounded

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

theorem encode (pos : 0 < κ) (cap : #J ≤ κ) (E : J → K κ → J → Prop)
    (d : J → ℕ)
    (deep : ∀ ⦃i c j⦄, E i c j → d i < d j)
    (lin : ∀ ⦃i c j a k⦄, E i c k → E j a k → (i = j ∧ c = a) ∨ E i c j ∨ E j a i)
    (wf : WellFounded (fun j i => ∃ c, E i c j)) :
    ∃ w : J → Word κ, Function.Injective w ∧ ∀ ⦃i c j⦄, E i c j → Exit (w i) c (w j) := by
  classical
  let r (j i : J) := ∃ c, E i c j
  let : WellFounded r := wf
  let ρ := WellFounded.rank r
  have small (i : J) : ρ i < (Order.succ κ).ord := by
    apply Cardinal.lt_ord.mpr
    apply lt_of_le_of_lt _ (Order.lt_succ κ)
    refine le_trans ?_ cap
    rw [← Cardinal.mk_toType]
    have lift (a : (ρ i).ToType) : ∃ j, ρ j = (a : Ordinal) :=
      WellFounded.mem_range_rank_of_le a.toOrd.2.le
    choose f hf using lift
    apply Cardinal.mk_le_of_injective (f := f)
    intro a b eq
    exact Ordinal.ToType.mk.symm.injective (Subtype.ext
      ((hf a).symm.trans ((congrArg ρ eq).trans (hf b))))
  let rank (i : J) : K (Order.succ κ) := Ordinal.ToType.mk ⟨ρ i,small i⟩
  have dec {i c j} (h : E i c j) : rank j < rank i :=
    Ordinal.ToType.mk.strictMono (show ρ j < ρ i from
      WellFounded.rank_lt_of_rel (show r j i from ⟨c,h⟩))
  obtain ⟨tag⟩ := (Cardinal.le_def _ _).mp (cap.trans_eq (mk_ord_toType κ).symm)
  let zero : K κ := Ordinal.ToType.mk ⟨0,Cardinal.ord_pos.mpr pos⟩
  let D (j : J) := {p : J × K κ | E p.1 p.2 j}
  have parent (j : J) (h : (D j).Nonempty) :
      ∃ p ∈ D j, ∀ q ∈ D j, d q.1 ≤ d p.1 := by
    have smallD : (D j).Finite := by
      apply Set.Finite.of_finite_image (f := fun p => d p.1)
      · exact (finite_Iio (d j)).subset (by rintro _ ⟨p,hp,rfl⟩; exact deep hp)
      · intro a ha b hb eq
        rcases lin ha hb with e|e|e
        · exact Prod.ext e.1 e.2
        · exact False.elim ((deep e).ne eq)
        · exact False.elim ((deep e).ne eq.symm)
    exact Set.exists_max_image _ _ smallD h
  let col (j : J) := if h : (D j).Nonempty then (parent j h).choose.2 else zero
  let label (j : J) : Letter κ := (rank j,col j,tag j)
  let rel (i j : J) := d i < d j
  have good : WellFounded rel := (measure d).wf
  let step (j : J) (old : ∀ i, rel i j → List (Letter κ)) :=
    if h : (D j).Nonempty then
      let p := parent j h
      old p.choose.1 (deep p.choose_spec.1) ++ [label p.choose.1]
    else []
  let stem := good.fix (C := fun _ => List (Letter κ)) step
  have rule (j : J) : stem j = if h : (D j).Nonempty then
      stem (parent j h).choose.1 ++ [label (parent j h).choose.1] else [] := good.fix_eq step j
  have valid (j : J) : (stem j ++ [label j]).Pairwise falls ∧
      ∀ a ∈ stem j, rank j < a.1 := by
    induction j using good.induction with
    | h j ih =>
      have first : (stem j).Pairwise falls ∧ ∀ a ∈ stem j, rank j < a.1 := by
        rw [rule]
        split
        next h =>
          let p := (parent j h).choose
          have ep : E p.1 p.2 j := (parent j h).choose_spec.1
          obtain ⟨pair,prior⟩ := ih p.1 (deep ep)
          refine ⟨pair,?_⟩
          intro a ha
          rcases List.mem_append.mp ha with h|h
          · exact (dec ep).trans (prior a h)
          · rw [List.mem_singleton.mp h]
            exact dec ep
        next => simp
      refine ⟨List.pairwise_append.mpr ⟨first.1,by simp,?_⟩,first.2⟩
      intro a ha b hb
      rw [List.mem_singleton.mp hb]
      exact first.2 a ha
  let w (j : J) : Word κ := ⟨stem j,label j,(valid j).1⟩
  refine ⟨w,fun i j eq => tag.injective (congrArg (fun x : Word κ => x.last.2.2) eq),?_⟩
  intro i c j
  induction j using good.induction with
  | h j ih =>
    intro hij
    have h : (D j).Nonempty := ⟨(i,c),hij⟩
    let p := (parent j h).choose
    have ep : E p.1 p.2 j := (parent j h).choose_spec.1
    have eq : letters (w j) = letters (w p.1) ++ [label j] := by
      change stem j ++ [label j] = _
      rw [rule,dite_eq_left h]
      rfl
    rcases lin hij ep with e|e|e
    · refine ⟨label j,?_,?_⟩
      · change col j = c
        rw [show col j = p.2 by simp [col,h,p],e.2]
      · rw [eq,e.1]
    · obtain ⟨a,ha,q⟩ := ih p.1 (deep ep) e
      exact ⟨a,ha,q.trans (eq.symm ▸ List.prefix_append _ [label j])⟩
    · exact False.elim ((deep e).not_ge ((parent j h).choose_spec.2 (i,c) hij))

end Erdos601.Words
#print axioms Erdos601.Words.encode
