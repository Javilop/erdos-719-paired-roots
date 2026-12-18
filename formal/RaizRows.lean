import RaizCross

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

/-- Each row contains an endpoint. -/
def Live (E : α → Finset β) (G : Finset α) : Prop :=
  ∀ e ∈ G, (E e).Nonempty

omit [DecidableEq α] in
theorem Live.zone (h : Live E G) (U : Finset β) : Live E (zone E G U) :=
  fun _ i => h _ (zone_sub E G U i)

omit [DecidableEq α] in
theorem zone_twice (E : α → Finset β) (G : Finset α) (U V : Finset β) :
    zone E (zone E G U) V = zone E G (U ∩ V) := by
  ext e
  simp only [zone,mem_filter,and_assoc,subset_inter_iff]

omit [DecidableEq α] in
theorem zone_drop (E : α → Finset β) (G : Finset α) (U W : Finset β) :
    zone E (zone E G U) (U \ W) = zone E G (U \ W) := by
  rw [zone_twice,inter_eq_right.mpr sdiff_subset]

omit [DecidableEq α] in
theorem cover_add (h : Pays E (zone E G (U \ W)) C) :
    Pays E (zone E G U) ((W ∩ U) ∪ C) := by
  intro e i
  obtain ⟨g,u⟩ := mem_filter.mp i
  by_cases k : Hit E W e
  · obtain ⟨x,j,q⟩ := k
    exact ⟨_,j,mem_union_left _ (mem_inter.mpr ⟨q,u j⟩)⟩
  have v : E e ⊆ U \ W := fun x j => mem_sdiff.mpr ⟨u j,fun q => k ⟨x,j,q⟩⟩
  obtain ⟨x,j,q⟩ := h e (mem_filter.mpr ⟨g,v⟩)
  exact ⟨_,j,mem_union_right _ q⟩

omit [DecidableEq α] in
theorem clear_drop (i : Q ⊆ zone E G W) (p : P ⊆ zone E G (U \ W)) :
    ∀ e ∈ P, Clear E Q e := by
  intro e j f k x l m
  exact (mem_sdiff.mp ((mem_filter.mp (p j)).2 l)).2 ((mem_filter.mp (i k)).2 m)

omit [DecidableEq α] [DecidableEq β] in
theorem apart (l : Live E Q) (f : ∀ e ∈ P, Clear E Q e) : Disjoint Q P := by
  refine disjoint_left.mpr ?_
  intro e i j
  obtain ⟨x,m⟩ := l _ i
  exact f _ j _ i _ m m

omit [DecidableEq α] in
theorem Strong.add_cost (h : Strong E (zone E G (U \ W)) d) :
    Strong E (zone E G U) (W.card + d) := by
  obtain ⟨P,p,i,C,c,j⟩ := h
  refine ⟨_,p.trans (zone_mono sdiff_subset),i,_,cover_add c,?_⟩
  have v := card_union_le (W ∩ U) C
  have w : (W ∩ U).card ≤ W.card := card_le_card inter_subset_left
  omega

omit [DecidableEq α] in
theorem pay_cross (c : Pays E (zone E G (U \ W)) C) :
    Pays E (zone E G U) (W ∪ C) :=
  (cover_add c).mono (union_subset_union inter_subset_left Subset.rfl)

end Sauer.Roots
