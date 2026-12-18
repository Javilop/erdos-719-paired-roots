import RaizSplit

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {γ : Type*} [DecidableEq γ] {a : β → γ} {s : β → Bool} {v w : γ}
variable {x y : β} {e : α} {b : γ → Bool}


structure Tight (E : α → Finset β) (Q : Finset α) (a : β → γ) : Prop where
  live : Q.Nonempty
  pair : PairRows E Q
  small : ((Q.biUnion E).image a).card ≤ Q.card
  forest : ∀ R ⊂ Q, Forest E R a

omit [DecidableEq α] in
theorem not_forest (h : ¬Forest E P a) : ∃ Q ⊆ P, Tight E Q a := by
  classical
  let L := P.powerset.filter fun R => R.Nonempty ∧ PairRows E R ∧
    ((R.biUnion E).image a).card ≤ R.card
  have g : L.Nonempty := by
    by_contra v
    exact h (fun Q i z w => lt_of_not_ge fun bad => v
      ⟨Q,mem_filter.mpr ⟨mem_powerset.mpr i,z,w,bad⟩⟩)
  obtain ⟨Q,u,v⟩ := L.exists_min_image card g
  obtain ⟨j,l,b',t⟩ := mem_filter.mp u
  have k := mem_powerset.mp j
  refine ⟨_,k,l,b',t,?_⟩
  intro R r S i m n
  by_contra! f
  have q : S ∈ L := mem_filter.mpr ⟨mem_powerset.mpr ((i.trans r.1).trans k),m,n,f⟩
  exact (card_lt_card r).not_ge ((v S q).trans (card_le_card i))

omit [DecidableEq α] in
theorem Tight.size (u : Tight E Q a) (g : Groups E Q) :
    (Q.biUnion E).card = Q.card * 2 := by
  have dis : (Q : Set α).PairwiseDisjoint E := by
    intro i p j q d
    exact disjoint_left.mpr fun x l r => d (g.separate _ p _ q _ l r)
  rw [card_biUnion dis, sum_congr rfl (g := fun _ => 2) u.pair]
  simp

omit [DecidableEq α] in
theorem Tight.outside (u : Tight E Q a) (g : Groups E P) (j : Q ⊆ P)
    (t : Twice (P.biUnion E) a) (i : e ∈ P) (k : e ∉ Q)
    (r : x ∈ E e) : a x ∉ (Q.biUnion E).image a := by
  intro m
  have w : x ∉ Q.biUnion E := by
    intro l
    obtain ⟨v,p,q⟩ := mem_biUnion.mp l
    exact k ((g.separate _ (j p) _ i _ q r) ▸ p)
  have f : insert x (Q.biUnion E) ⊆ P.biUnion E := by
    refine insert_subset (mem_biUnion.mpr ⟨_,i,r⟩) ?_
    intro z s'
    obtain ⟨v,p,q⟩ := mem_biUnion.mp s'
    exact mem_biUnion.mpr ⟨_,j p,q⟩
  have c := (t.sub f).count
  rw [card_insert_of_notMem w,image_insert,insert_eq_of_mem m,u.size (g.sub j)] at c
  have b' := u.small
  omega

end Sauer.Roots
