module
public import Mathlib.SetTheory.Cardinal.Arithmetic

@[expose] public section


namespace Erdos601.PrefixCodes
open Set Cardinal
universe u
variable {I D : Type u} [LinearOrder I] [LinearOrder D]
variable (X : D → Set D)

/-- An admissible next point is strictly past a bound for both the code and the prefix. -/
def Ready (A : Set D) (j : I) (f : ∀ k, k < j → D) (x : D) : Prop :=
  ∃ a < x, (∀ k hk, f k hk ≤ a) ∧
    ∃ b ≤ a, X b = {y ∈ A | ∃ k, ∃ hk, y ≤ f k hk}

variable [WellFoundedLT I] [WellFoundedLT D]

/-- Cofinality and approachability are needed only for prefixes with entries in A. -/
def Available (A : Set D) : Prop :=
  ∀ (j : I) (f : ∀ k, k < j → A), ∃ x : A, Ready X A j (fun k hk => (f k hk).val) x

noncomputable def pick (A : Set D) (ok : Available (I := I) X A)
    (j : I) (f : ∀ k, k < j → A) : A :=
  wellFounded_lt.min _ (show {x : A | Ready X A j (fun k hk => (f k hk).val) x}.Nonempty
    from ok j f)

noncomputable def thin (A : Set D) (ok : Available (I := I) X A) : I → A :=
  wellFounded_lt.fix (pick X A ok)

theorem least (A : Set D) (ok : Available (I := I) X A) (j : I) :
    IsLeast {x ∈ A | Ready X A j (fun k _ => thin X A ok k) x}
      (thin X A ok j).val := by
  have eq : thin X A ok j = pick X A ok j (fun k _ => thin X A ok k) :=
    wellFounded_lt.fix_eq (pick X A ok) j
  rw [eq]
  let F := {x : A | Ready X A j (fun k _ => thin X A ok k) x}
  have ne : F.Nonempty := ok j (fun k _ => thin X A ok k)
  refine ⟨⟨Subtype.property _, wellFounded_lt.min_mem F ne⟩, ?_⟩
  intro x hx
  exact le_of_not_gt (wellFounded_lt.not_lt_min F (show (⟨x,hx.1⟩ : A) ∈ F from hx.2))

/-- Two runs giving the same downward closure agree up to that cut, even at limits. -/
theorem recover (A B : Set D) (ha : Available (I := I) X A) (hb : Available (I := I) X B)
    (j : I) (cut : {y ∈ A | ∃ k < j, y ≤ (thin X A ha k).val} =
      {y ∈ B | ∃ k < j, y ≤ (thin X B hb k).val}) :
    ∀ k < j, (thin X A ha k).val = (thin X B hb k).val := by
  intro k
  induction k using (wellFounded_lt (α := I)).induction with
  | h k ih =>
    intro hkj
    have prev : {y ∈ A | ∃ l < k, y ≤ (thin X A ha l).val} =
        {y ∈ B | ∃ l < k, y ≤ (thin X B hb l).val} := by
      ext y
      constructor
      · rintro ⟨hy,l,hl,le⟩
        have hy' : y ∈ {z ∈ A | ∃ l < j, z ≤ (thin X A ha l).val} :=
          ⟨hy,l,hl.trans hkj,le⟩
        rw [cut] at hy'
        exact ⟨hy'.1,l,hl,le.trans_eq (ih l hl (hl.trans hkj))⟩
      · rintro ⟨hy,l,hl,le⟩
        have hy' : y ∈ {z ∈ B | ∃ l < j, z ≤ (thin X B hb l).val} :=
          ⟨hy,l,hl.trans hkj,le⟩
        rw [← cut] at hy'
        exact ⟨hy'.1,l,hl,le.trans_eq (ih l hl (hl.trans hkj)).symm⟩
    have left := least X A ha k
    have right := least X B hb k
    apply le_antisymm
    · apply left.2
      have mem : (thin X B hb k).val ∈ {z ∈ B | ∃ l < j, z ≤ (thin X B hb l).val} :=
        ⟨(thin X B hb k).property,k,hkj,le_rfl⟩
      rw [← cut] at mem
      obtain ⟨a,lt,bound,b,le,eq⟩ := right.1.2
      simp only [exists_prop] at eq
      exact ⟨mem.1,a,lt,fun l hl => (ih l hl (hl.trans hkj)).trans_le (bound l hl),
        b,le,by simpa only [exists_prop] using eq.trans prev.symm⟩
    · apply right.2
      have mem : (thin X A ha k).val ∈ {z ∈ A | ∃ l < j, z ≤ (thin X A ha l).val} :=
        ⟨(thin X A ha k).property,k,hkj,le_rfl⟩
      rw [cut] at mem
      obtain ⟨a,lt,bound,b,le,eq⟩ := left.1.2
      simp only [exists_prop] at eq
      exact ⟨mem.1,a,lt,fun l hl => (ih l hl (hl.trans hkj)).symm.trans_le (bound l hl),
        b,le,by simpa only [exists_prop] using eq.trans prev⟩

/-- One fixed table, indexed by codes and stages, recovers every thinned prefix. -/
theorem table [Nonempty D] :
    ∃ decode : D → I → I → D, ∀ A (ha : Available (I := I) X A) (j : I),
      ∃ a < (thin X A ha j).val, ∃ b ≤ a,
        ∀ k < j, decode b j k = (thin X A ha k).val ∧ decode b j k ≤ a := by
  classical
  let good (b : D) (j : I) (A : Set D) := ∃ ha : Available (I := I) X A,
    X b = {y ∈ A | ∃ k < j, y ≤ (thin X A ha k).val}
  let decode (b : D) (j : I) (k : I) :=
    if h : ∃ A, good b j A then (thin X h.choose h.choose_spec.choose k).val
    else Classical.arbitrary D
  refine ⟨decode,fun A ha j => ?_⟩
  obtain ⟨a,lt,bound,b,le,eq⟩ := (least X A ha j).1.2
  simp only [exists_prop] at eq
  have h : ∃ U, good b j U := ⟨A,ha,eq⟩
  refine ⟨a,lt,b,le,fun k hk => ?_⟩
  have val : decode b j k = (thin X A ha k).val := by
    unfold decode
    rw [dite_eq_left h]
    exact recover X _ _ _ _ j (h.choose_spec.choose_spec.symm.trans eq) k hk
  exact ⟨val,val.trans_le (bound k hk)⟩

end Erdos601.PrefixCodes
#print axioms Erdos601.PrefixCodes.table
