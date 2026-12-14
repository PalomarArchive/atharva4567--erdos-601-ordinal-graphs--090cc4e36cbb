module
public import Erdos601NullCovering

@[expose] public section


/-! Simultaneous restoration at a proper stage of singular fusion. -/
namespace Erdos601.BatchRestore

open Set Cardinal Ordinal
open scoped Cardinal Ordinal

universe u
variable {J : Type u} {L : J → Type u} {Y : J → Type u}

/-- A bad outcome for a request determines a single value at its birth index.
The witnesses need not agree anywhere else. -/
theorem avoid (bad : ∀ j, Y j → (∀ i, L i) → Prop)
    (small : ∀ j, #(Y j) < #(L j))
    (conflict : ∀ j y q r, bad j y q → bad j y r → q j = r j) :
    ∃ q : ∀ i, L i, ∀ j y, ¬ bad j y q := by
  classical
  have pick (j : J) : ∃ a : L j, ∀ y q, bad j y q → q j ≠ a := by
    let Z := {y : Y j | ∃ q, bad j y q}
    let f (y : Z) := y.property.choose j
    have notOnto : ¬ Function.Surjective f := by
      intro h
      exact (small j).not_ge ((Cardinal.mk_le_of_surjective h).trans
        (Cardinal.mk_set_le _))
    obtain ⟨a,ha⟩ := not_forall.mp notOnto
    refine ⟨a,fun y q byq e => ?_⟩
    let z : Z := ⟨y,q,byq⟩
    exact ha ⟨z,(conflict j y _ q z.property.choose_spec byq).trans e⟩
  choose q hq using pick
  exact ⟨q,fun j y h => hq j y q h rfl⟩

variable {V : Type u}

/-- Closed ancestry from the old joint antichain into a domain is single-valued.
Deleted strict ancestors can all be put in one fixed exceptional set. -/
def remSet {W : Type u} (hit : V → W → Prop) (E : Set W) (S : Set V) : Set W :=
  {x | x ∉ E ∧ ¬ ∃ a ∈ S, hit a x}

theorem two_choices {W : Type u} [LinearOrder W] [WellFoundedLT W]
    (γ : Ordinal.{u}) (full : typeLT W = ω ^ γ)
    (hit : V → W → Prop) (unique : ∀ a b x, hit a x → hit b x → a = b)
    (E : Set W) (few : inheritedType E < ω ^ γ)
    (A B : Set V) (disj : Disjoint A B) :
    inheritedType (remSet hit E A) = ω ^ γ ∨ inheritedType (remSet hit E B) = ω ^ γ := by
  have cover : E ∪ (remSet hit E A ∪ remSet hit E B) = Set.univ := by
    refine eq_univ_of_forall (fun x => ?_)
    by_cases hx : x ∈ E
    · exact Or.inl hx
    right
    by_cases ha : ∃ a ∈ A, hit a x
    · refine Or.inr ⟨hx,?_⟩
      obtain ⟨a,aa,ax⟩ := ha
      rintro ⟨b,bb,bx⟩
      exact Set.disjoint_left.mp disj aa ((unique b a x bx ax) ▸ bb)
    · exact Or.inl ⟨hx,ha⟩
  have h := (omega_power_binary_cover γ W full E _ cover).resolve_left few.ne
  let T := remSet hit E A ∪ remSet hit E B
  let U := {x : T | x.val ∈ remSet hit E A}
  let Z := {x : T | x.val ∈ remSet hit E B}
  have hz : U ∪ Z = Set.univ := eq_univ_of_forall (fun x => x.property)
  have liftType (S : Set W) (hs : S ⊆ T) :
      inheritedType {x : T | x.val ∈ S} = inheritedType S := by
    let e : {x : T | x.val ∈ S} ≃o S :=
      { toFun := fun x => ⟨x.val.val,x.property⟩
        invFun := fun x => ⟨⟨x.val,hs x.property⟩,x.property⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    exact e.ordinalType_congr
  have r := omega_power_binary_cover γ T h U Z hz
  unfold U Z at r
  rw [liftType _ Set.subset_union_left, liftType _ Set.subset_union_right] at r
  exact r

/-- Retain the full types in *all* active requests, allowing a different
number of choices at each birth index. S j q omits irrelevant earlier batches. -/
theorem restore (small : ∀ j, #(Y j) < #(L j))
    (W : ∀ j, Y j → Type u) [∀ j y, LinearOrder (W j y)] [∀ j y, WellFoundedLT (W j y)]
    (γ : ∀ j, Y j → Ordinal.{u}) (full : ∀ j y, typeLT (W j y) = ω ^ γ j y)
    (hit : ∀ j y, V → W j y → Prop)
    (unique : ∀ j y a b x, hit j y a x → hit j y b x → a = b)
    (E : ∀ j y, Set (W j y)) (few : ∀ j y, inheritedType (E j y) < ω ^ γ j y)
    (S : J → (∀ i, L i) → Set V)
    (sep : ∀ j q r, q j ≠ r j → Disjoint (S j q) (S j r)) :
    ∃ q : ∀ i, L i, ∀ j y,
      inheritedType (remSet (hit j y) (E j y) (S j q)) = ω ^ γ j y := by
  let bad (j : J) (y : Y j) (q : ∀ i, L i) :=
    inheritedType (remSet (hit j y) (E j y) (S j q)) ≠ ω ^ γ j y
  have h : ∀ j y q r, bad j y q → bad j y r → q j = r j := by
    intro j y q r hq hr
    by_contra ne
    exact hr ((two_choices _ (full j y) _ (unique j y) _ (few j y)
      _ _ (sep j q r ne)).resolve_left hq)
  obtain ⟨q,good⟩ := avoid bad small h
  exact ⟨q,fun j y => not_ne_iff.mp (good j y)⟩

/-- At each stage every possible restriction has a coordinate of its own. -/
theorem final_schedule {I B : Type u} (parts : (I → B) → Set V)
    (q : I → B) (full : ∀ s, #(parts s) = #V) :
    #({x : V | ∃ s, x ∈ parts s ∧ ∀ j, s j = q j} : Set V) = #V := by
  refine le_antisymm (Cardinal.mk_set_le _) ?_
  exact (full q).symm.le.trans (Cardinal.mk_le_mk_of_subset
    (fun _ hx => ⟨q,hx,fun _ => rfl⟩))

end Erdos601.BatchRestore
#print axioms Erdos601.BatchRestore.avoid
#print axioms Erdos601.BatchRestore.two_choices
#print axioms Erdos601.BatchRestore.restore
#print axioms Erdos601.BatchRestore.final_schedule
