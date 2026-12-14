module
public import Erdos601WordTheorem

@[expose] public section

namespace Erdos601.Words
open Set Cardinal Ordinal
open scoped Cardinal Ordinal
universe u
variable {κ : Cardinal.{u}} {J V : Type u}

private theorem pref {s t u : List V} (a : s <+: u) (b : t <+: u)
    (h : s.length ≤ t.length) : s <+: t := by
  rw [List.prefix_iff_eq_take] at a b
  rw [a,b]
  exact List.take_prefix_take_left h

variable (tag : (J ×ₗ K κ) ↪ K κ)
def coded (w : J → Word κ) (x y : J ×ₗ K κ) :=
  Exit (w (ofLex x).1) (tag x) (w (ofLex y).1)

def codedGraph (w : J → Word κ) : SimpleGraph (J ×ₗ K κ) where
  Adj x y := coded tag w x y ∨ coded tag w y x
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => lt_irrefl _ (short (h.elim id id))⟩

theorem codedSafe (w : J → Word κ) : Rayless (codedGraph tag w) := by
  rintro ⟨f,h,g⟩
  refine noRay (r := coded tag w) (fun x => (letters (w (ofLex x).1)).length)
    (fun x => (w (ofLex x).1).last.1) (fun _ _ => short) (fun _ _ => lower) ?_ ?_ f h g
  · intro x y z a b
    obtain ⟨l,e,p⟩ := a
    exact ⟨l,e,p.trans (project b)⟩
  · intro x y z a b
    rcases lt_trichotomy (letters (w (ofLex x).1)).length
      (letters (w (ofLex y).1)).length with lt|eq|gt
    · exact .inr (.inl (prior a (project b) lt))
    · have e := wordEq ((pref (project a) (project b) eq.le).eq_of_length eq)
      unfold coded at a
      rw [e] at a
      exact .inl (tag.injective (colorEq a b))
    · exact .inr (.inr (prior b (project a) gt))

theorem arbitrary {b : Ordinal.{u}} (inf : ℵ₀ ≤ κ) (size : b.card ≤ κ)
    (part : Partition (κ.ord * b)) : ∀ w : b.ToType → Word κ,
    ∃ S : Set b.ToType, typeLT S = b ∧ ∀ i ∈ S, ∃ c, ∀ j ∈ S, ¬ Exit (w i) c (w j) := by
  intro w
  have pos := aleph0_pos.trans_le inf
  have card : #(b.ToType ×ₗ K κ) ≤ #(K κ) := by
    change #(b.ToType × K κ) ≤ _
    rw [mk_prod,Cardinal.lift_id,Cardinal.lift_id,mk_toType,mk_ord_toType]
    exact (mul_le_mul' size le_rfl).trans (Cardinal.mul_eq_self inf).le
  obtain ⟨code⟩ := (Cardinal.le_def _ _).mp card
  let e := (blocks κ b).symm
  have ray : Rayless ((codedGraph code w).comap e) := by
    rintro ⟨f,h,g⟩
    exact codedSafe code w ⟨e ∘ f,e.injective.comp h,g⟩
  obtain ⟨A,free,full⟩ := part _ ray
  let S := range (fun x : A => (ofLex (e x.val)).1)
  refine ⟨S,le_antisymm ((OrderEmbedding.subtype _).ltEmbedding.ordinal_type_le.trans_eq
    (type_toType b)) ?_,?_⟩
  · let f : A → S ×ₗ K κ := fun x =>
      toLex (⟨(ofLex (e x.val)).1,mem_range_self x⟩,(ofLex (e x.val)).2)
    have mono : StrictMono f := by
      intro x y xy
      rcases Prod.Lex.lt_iff.mp (e.strictMono (show x.val < y.val from xy)) with h|⟨h,k⟩
      · exact Prod.Lex.lt_iff.mpr (.inl h)
      · exact Prod.Lex.lt_iff.mpr (.inr ⟨Subtype.ext h,k⟩)
    have bound := (OrderEmbedding.ofStrictMono f mono).ltEmbedding.ordinal_type_le
    rw [product,full] at bound
    by_contra! lt
    exact (mul_lt_mul_of_pos_left lt (Cardinal.ord_pos.mpr pos)).not_ge bound
  · rintro _ ⟨x,rfl⟩
    refine ⟨code (e x.val),?_⟩
    rintro _ ⟨y,rfl⟩ h
    exact free x.property y.property (show (codedGraph code w).Adj (e x.val) (e y.val) from .inl h)


end Erdos601.Words
#print axioms Erdos601.Words.arbitrary
