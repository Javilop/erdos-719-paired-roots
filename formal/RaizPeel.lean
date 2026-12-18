import RaizKonig

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {x : β} {T : Finset β}

/-- Protection on side U. The neighbour has only x as a neighbour
and is outside D, the set of high vertices. -/
def Protected (E : α → Finset β) (G : Finset α) (U D : Finset β) (x : β) : Prop :=
  x ∈ U → ∃ y ∉ D, (∃ e ∈ zone E G U, E e = {x,y}) ∧
    ∀ e ∈ zone E G U, y ∈ E e → x ∈ E e

/-- Deleting high vertices preserves protection, even at a deleted vertex. -/
theorem Protected.drop (p : Protected E G U D x) (w : W ⊆ D) :
    Protected E G (U \ W) D x := by
  intro i
  obtain ⟨y,a,⟨e,j,k⟩,l⟩ := p (mem_sdiff.mp i).1
  refine ⟨y,a,⟨e,?_,k⟩,fun e b => l e (zone_mono sdiff_subset b)⟩
  obtain ⟨g,b⟩ := mem_filter.mp j
  refine mem_filter.mpr ⟨g,fun z m => mem_sdiff.mpr ⟨b m,?_⟩⟩
  rw [k] at m
  rcases mem_insert.mp m with rfl|m
  · exact (mem_sdiff.mp i).2
  rw [mem_singleton.mp m]
  exact fun r => a (w r)

/-- Buy all protected high vertices together. Their leaf edges give a
matching, and no row of the graph after deletion meets that matching. -/
theorem protected_matching (i : T ⊆ D) (p : ∀ x ∈ T, Protected E G U D x) :
    ∃ M ⊆ zone E G U, Match E M ∧ M.card = (T ∩ U).card ∧ Live E M ∧
      ∀ e ∈ zone E G (U \ T), Clear E M e := by
  have pick (x : ↥(T ∩ U)) := p x.val (mem_inter.mp x.property).1 (mem_inter.mp x.property).2
  choose f out edge leaf using pick
  have inj : Function.Injective f := by
    intro x z eq
    obtain ⟨e,g,u⟩ := edge z
    have a := leaf x e g (by simp [eq,u])
    rw [u] at a
    rcases mem_insert.mp a with c|c
    · exact Subtype.ext c
    exact (out z ((mem_singleton.mp c) ▸ i (mem_inter.mp x.property).1)).elim
  have miss (x : ↥(T ∩ U)) (j : f x ∈ T ∩ U) := out x (i (mem_inter.mp j).1)
  obtain ⟨M,k,m,a,h⟩ := exterior E (zone E G U) (T ∩ U) f inj miss edge
  refine ⟨M,k,m,a,?_,?_⟩
  · intro e j
    obtain ⟨x,b⟩ := h e j
    exact ⟨x.val,by simp [b]⟩
  intro e j r z v u d
  obtain ⟨x,b⟩ := h r z
  have no : x.val ∉ E e := fun c =>
    (mem_sdiff.mp ((mem_filter.mp j).2 c)).2 (mem_inter.mp x.property).1
  rw [b] at d
  rcases mem_insert.mp d with rfl|d
  · exact no u
  exact no (leaf x e (zone_mono sdiff_subset j) ((mem_singleton.mp d) ▸ u))

/-- The matching and the covering produced by peeling have equal cost. -/
theorem peel (i : T ⊆ D) (p : ∀ x ∈ T, Protected E G U D x)
    (h : Strong E (zone E G (U \ T)) d) : Strong E (zone E G U) d := by
  classical
  obtain ⟨M,k,m,a,l,b⟩ := protected_matching i p
  obtain ⟨N,j,n,C,c,w⟩ := h
  have sep := fun e t => b e (j t)
  refine ⟨_,union_subset k (j.trans (zone_mono sdiff_subset)),
    m.glue n sep,_,cover_add c,?_⟩
  rw [card_union_of_disjoint (apart l sep)]
  have g := card_union_le (T ∩ U) C
  omega

theorem protected_bipartite (i : T ⊆ D) (p : ∀ x ∈ T, Protected E G U D x)
    (b : Bi E (zone E G (U \ T))) : Strong E (zone E G U) 0 :=
  peel i p (konig b)

end Sauer.Roots
