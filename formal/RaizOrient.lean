import RaizEdge

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Both routings and all protected positions prescribed by the groups. -/
theorem orientations [Nonempty α] [Nonempty β] {K : Finset (Finset β)}
    (h : Graph E G B D) (g : Groups id K) (k : ∀ F ∈ K, F ⊆ flex E G D) :
    ∃ I U V, Best E G B D I ∧ U ⊆ B \ I ∧ V ⊆ B \ I ∧
      Routed E G (B \ I) U V ∧ Routed E G (B \ I) V U ∧ Orders E G D U V id K ∧
      (∀ x ∈ D, x ∉ flex E G D → x ∈ U) := by
  obtain ⟨I,a⟩ := best_marks E G B D
  obtain ⟨r,l⟩ := select_roots (a.toValid.narrow h)
  obtain ⟨p,t⟩ := a.orders h l g k
  have one := l.routing a.toValid h (opposite p)
  rw [opposite_twice] at one
  have two := l.routing a.toValid h p
  refine ⟨I,_,_,a,l.inside _,l.inside _,one,two,t,?_⟩
  intro x i m
  have empty : marks E G I x = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    intro z j
    obtain ⟨d,v⟩ := mem_marks.mp j
    exact m (mem_flex.mpr ⟨i,z,d,(mem_sdiff.mp (a.low v)).2⟩)
  have cut : {x} ∈ blocks (marks E G I) (B \ I) := by
    apply mem_blocks.mpr
    refine ⟨singleton_subset_iff.mpr (a.toValid.ready h i),by simp [empty],?_⟩
    intro W d
    have z := card_lt_card d
    rw [card_singleton] at z
    omega
  exact mem_image.mpr ⟨_,cut,mem_singleton.mp (l.here _ cut _)⟩

omit [DecidableEq α] in
theorem add_singleton (xD : x ∈ flex E G D) (xZ : x ∈ Z) :
    Groups id (insert {x} (corridors E G D Z)) ∧
      ∀ F ∈ insert {x} (corridors E G D Z), F ⊆ flex E G D := by
  have t := corridor_groups E G D Z
  refine ⟨⟨t.separate.push ?_,?_,?_⟩,?_⟩
  · intro F i y j k
    obtain ⟨⟨v,_,rfl⟩,_⟩ := mem_corridors.mp i
    exact (mem_corridor.mp k).2.1 ((mem_singleton.mp j).symm ▸ xZ)
  · intro F i
    rcases mem_insert.mp i with rfl|a
    · exact ⟨x,mem_singleton_self _⟩
    exact t.live _ a
  · intro F i H j u v
    have a : F = {x} := (mem_insert.mp i).resolve_right (fun k => (mem_corridors.mp k).2.not_gt u)
    have b : H = {x} := (mem_insert.mp j).resolve_right (fun k => (mem_corridors.mp k).2.not_gt v)
    exact a.trans b.symm
  intro F i
  rcases mem_insert.mp i with rfl|k
  · exact singleton_subset_iff.mpr xD
  exact corridor_sub k

end Sauer.Roots
