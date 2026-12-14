module
public import Erdos601BatchRestore
public import Erdos601Graph

@[expose] public section


namespace Erdos601.ScalarFusion
open Set Cardinal Ordinal BatchRestore
open scoped Cardinal Ordinal
universe u
variable {I Y V : Type u} {L : I → Type u} [∀ i, LinearOrder (L i)]

/-- Only requests relevant to coordinate i count against its cofinality.
There need not be a common coordinate of agreement for all bad vectors. -/
theorem tail_restore (active : I → Set Y)
    (room : ∀ i, ∀ f : active i → L i, ∃ b, ∀ y, f y ≤ b)
    (zero : ∀ i, L i)
    (W : Y → Type u) [∀ y, LinearOrder (W y)] [∀ y, WellFoundedLT (W y)]
    (γ : Y → Ordinal.{u}) (full : ∀ y, typeLT (W y) = ω ^ γ y)
    (hit : ∀ y, V → W y → Prop)
    (unique : ∀ y a b x, hit y a x → hit y b x → a = b)
    (E : ∀ y, Set (W y)) (few : ∀ y, inheritedType (E y) < ω ^ γ y)
    (S : Y → (∀ i, L i) → Set V)
    (sep : ∀ y q r, (∀ i, y ∈ active i → q i ≠ r i) → Disjoint (S y q) (S y r)) :
    ∃ b : ∀ i, L i, ∀ q : ∀ i, L i, (∀ i, b i < q i) → ∀ y,
      inheritedType (remSet (hit y) (E y) (S y q)) = ω ^ γ y := by
  classical
  let bad (y : Y) (q : ∀ i, L i) :=
    inheritedType (remSet (hit y) (E y) (S y q)) ≠ ω ^ γ y
  have pick (y : Y) : ∃ r, (∃ q, bad y q) → bad y r := by
    by_cases h : ∃ q, bad y q
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨zero, fun e => (h e).elim⟩
  choose r hr using pick
  choose b hb using fun i => room i (fun y => r y.val i)
  refine ⟨b, fun q hq y => ?_⟩
  by_contra fail
  have dis := sep y (r y) q (fun i hi =>
    ((hb i ⟨y,hi⟩).trans_lt (hq i)).ne)
  exact fail ((two_choices _ (full y) _ (unique y) _ (few y) _ _ dis).resolve_left
    (hr y ⟨q,fail⟩))

variable [LinearOrder I]
abbrev Rows (L : I → Type u) := ∀ i, I → L i
abbrev Rules (L : I → Type u) := I → Rows L → ∀ i, L i

def Causal (B : Rules L) : Prop :=
  ∀ j q r, (∀ h k, h < k → k < j → q h k = r h k) → B j q = B j r

def Beats (B : Rules L) (q : Rows L) : Prop :=
  ∀ i j, i < j → B j q i < q i j

/-- A test at index a knows only g on indices at most a.
The club and recursion inputs are explicit. -/
theorem synchronize {D : Type u} [LinearOrder D]
    (S : ∀ i, Set (I → L i)) (B : Rules L) (causal : Causal B)
    (test : D → I → Set (I → D))
    (g : ∀ i, D → L i)
    (raised : ∀ a j u, u ∈ test a j → ∀ i, i < j → ∀ d, a < d →
      B j (fun h k => g h (u k)) i < g i d)
    (t : I → D) (coded : ∀ j, ∃ a < t j, ∃ u ∈ test a j, ∀ k, k < j → u k = t k)
    (agrees : ∀ i, (fun k => g i (t k)) ∈ S i) :
    ∃ q : Rows L, (∀ i, q i ∈ S i) ∧ Beats B q := by
  refine ⟨fun i k => g i (t k), agrees, fun i j hij => ?_⟩
  obtain ⟨a,ha,u,hu,he⟩ := coded j
  have eq := causal j (fun h k => g h (t k)) (fun h k => g h (u k))
    (fun h k _ hk => congrArg (g h) (he k hk).symm)
  exact (congrFun eq i).symm ▸ raised a j u hu i hij (t j) ha

/-- The recursive part of synchronization. P is the supremum of prior
values. H strictly dominates the tests at one index. Guessing is required
only for curves obtained by taking suprema of strictly increasing rows. -/
theorem sync_of_guess {D : Type u} [LinearOrder D] [WellFoundedLT D]
    (S : ∀ i, Set (I → L i)) (test : D → I → Set (I → D))
    (bounded : ∀ a j u, u ∈ test a j → ∀ k, k < j → u k ≤ a)
    (P : ∀ i, (a : D) → (∀ x : D, x < a → L i) → L i)
    (major : ∀ i a f x hx, f x hx ≤ P i a f)
    (H : ∀ i, (a : D) → L i → (∀ j, (test a j) → L i) → L i)
    (high : ∀ i a z F, z < H i a z F ∧ ∀ j u, F j u < H i a z F)
    (guess : ∀ w : ∀ i, D → L i, (∀ i, StrictMono (w i)) →
      ∃ t : I → D, (∀ j, ∃ a < t j, ∃ u ∈ test a j, ∀ k, k < j → u k = t k) ∧
        ∀ i, (fun k => P i (t k) (fun x _ => w i x)) ∈ S i)
    (B : Rules L) (causal : Causal B) :
    ∃ q : Rows L, (∀ i, q i ∈ S i) ∧ Beats B q := by
  classical
  let step (a : D) (old : ∀ x : D, x < a → ∀ i, L i) (i : I) :=
    let val (h : I) (d : D) := P h (min d a)
      (fun x hx => old x (lt_of_lt_of_le hx (min_le_right d a)) h)
    H i a (P i a (fun x hx => old x hx i))
      (fun j u => B j (fun h k => val h (u.val k)) i)
  let w : D → ∀ i, L i := wellFounded_lt.fix step
  have unfoldW (a : D) : w a = step a (fun x _ => w x) :=
    wellFounded_lt.fix_eq step a
  let g (i : I) (a : D) := P i a (fun x _ => w x i)
  have big (a : D) (i : I) : g i a < w a i ∧
      ∀ j (u : test a j), B j (fun h k => g h (min (u.val k) a)) i < w a i := by
    have eq := congrFun (unfoldW a) i
    rw [eq]
    exact high i a (g i a) (fun j u => B j (fun h k => g h (min (u.val k) a)) i)
  have mono (i : I) : StrictMono (fun a => w a i) :=
    fun a b hab => lt_of_le_of_lt (major i b (fun x _ => w x i) a hab) (big b i).1
  obtain ⟨t,code,ok⟩ := guess (fun i a => w a i) mono
  refine synchronize S B causal test g ?_ t code ok
  intro a j u hu i _ d had
  have eq := causal j (fun h k => g h (u k)) (fun h k => g h (min (u k) a))
    (fun h k _ hk => congrArg (g h) (min_eq_left (bounded a j u hu k hk)).symm)
  rw [eq]
  exact ((big a i).2 j ⟨u,hu⟩).trans_le (major i d (fun x _ => w x i) a had)

/-- Conditional graph endpoint. The input construction must supply the
batch and ordinal expansion guarantees for every legal play. -/
theorem partition_of_batches (α : Ordinal.{u}) (S : ∀ i, Set (I → L i))
    (sync : ∀ B : Rules L, Causal B → ∃ q : Rows L, (∀ i, q i ∈ S i) ∧ Beats B q)
    (build : ∀ p : α.ToType → List α.ToType, (∀ v, (p v).getLast? = some v) →
      ∃ (B : Rules L) (A : Rows L → ∀ i, (I → L i) → Set α.ToType), Causal B ∧
      ∀ q, Beats B q →
        (∀ j, GraphIndependent (pathComparability p)
          (⋃ i ≤ j, ⋃ s ∈ S i, ⋃ (_ : ∀ k, i < k → k ≤ j → s k = q i k), A q i s)) ∧
        (∀ r : Rows L, (∀ i, r i ∈ S i) → inheritedType (⋃ i, A q i (r i)) = α)) :
    Partition α := by
  intro G hg
  obtain ⟨_,p,_,hp,sub,_⟩ := exists_normal_rayless_comparability hg
  obtain ⟨B,A,hB,ha⟩ := build p (fun v => (hp v).2)
  obtain ⟨q,hq,win⟩ := sync B hB
  obtain ⟨anti,big⟩ := ha q win
  refine ⟨_,?_,big q hq⟩
  intro x y hx hy edge
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  apply anti (max i j) _ _ (sub edge)
  · exact mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨le_max_left i j,mem_iUnion.mpr
      ⟨q i,mem_iUnion.mpr ⟨hq i,mem_iUnion.mpr ⟨fun _ _ _ => rfl,hi⟩⟩⟩⟩⟩
  · exact mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨le_max_right i j,mem_iUnion.mpr
      ⟨q j,mem_iUnion.mpr ⟨hq j,mem_iUnion.mpr ⟨fun _ _ _ => rfl,hj⟩⟩⟩⟩⟩

end Erdos601.ScalarFusion
#print axioms Erdos601.ScalarFusion.tail_restore
#print axioms Erdos601.ScalarFusion.synchronize
#print axioms Erdos601.ScalarFusion.sync_of_guess
#print axioms Erdos601.ScalarFusion.partition_of_batches
