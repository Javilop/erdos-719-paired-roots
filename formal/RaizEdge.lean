import RaizOne
import RaizAdjacent

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

omit [DecidableEq α] in
theorem near_mono_graph (i : Q ⊆ G) (x : β) : near E Q x ⊆ near E G x := by
  intro y j
  obtain ⟨d,r,g,u,v⟩ := mem_near.mp j
  exact mem_near.mpr ⟨d,r,i g,u,v⟩

omit [DecidableEq α] in
theorem Graph.sub (h : Graph E G B D) (i : Q ⊆ G) : Graph E Q B D := by
  refine ⟨h.high,fun _ j => h.range _ (i j),fun _ j => h.pairs _ (i j),?_,?_⟩
  · intro r j s k d
    exact h.simple (i j) (i k) d
  intro t u w
  exact (card_le_card (near_mono_graph i t)).trans (h.degree t u w)

omit [DecidableEq α] in
theorem Path.mono {b : Bool} (p : Path E Q x y U b) (i : Q ⊆ G) :
    Path E G x y U b := by
  induction p with
  | start => exact .start
  | extend _ a d ih => exact .extend ih (near_mono_graph i _ a) d

omit [DecidableEq α] in
theorem OddCycle.mono (c : OddCycle E Q U) (i : Q ⊆ G) : OddCycle E G U := by
  obtain ⟨x,y,z,S,t,d,a,b,p⟩ := c
  exact ⟨_,_,_,_,t,d,near_mono_graph i x a,near_mono_graph i x b,p.mono i⟩

omit [DecidableEq α] in
theorem Best.high_cycle (a : Best E G B D I) (h : Graph E G B D) (u : U ⊆ B \ I)
    (c : OddCycle E G U) : U ⊆ D := by
  intro t i
  by_contra v
  obtain ⟨y,j,z,k,d,w,f⟩ := c.through i
  exact d (a.only h (u i) v w (mem_sdiff.mp (u j)).2 f (mem_sdiff.mp (u k)).2)

theorem Graph.cut (h : Graph E G B D) (j : e ∈ G) :
    Sparse E (G \ {e}) (E e) := by
  intro x i y f b
  obtain ⟨w,z,g,k,v⟩ := mem_near.mp b
  obtain ⟨m,n⟩ := mem_sdiff.mp g
  exact n (mem_singleton.mpr (h.simple m j ((h.ends m k v w.symm).trans
    (h.ends j i f w.symm).symm)))

theorem Protected.cut (a : Protected E G U D x) (j : E e ⊆ D) :
    Protected E (G \ {e}) U D x := by
  intro u
  obtain ⟨v,d,⟨f,k,t⟩,l⟩ := a u
  obtain ⟨g,i⟩ := mem_filter.mp k
  have n : f ∉ ({e} : Finset α) := by
    intro w
    have m : v ∈ E f := by simp [t]
    exact d (j ((mem_singleton.mp w) ▸ m))
  refine ⟨v,d,⟨f,mem_filter.mpr ⟨mem_sdiff.mpr ⟨g,n⟩,i⟩,t⟩,?_⟩
  intro r p
  obtain ⟨z,h⟩ := mem_filter.mp p
  exact l r (mem_filter.mpr ⟨(mem_sdiff.mp z).1,h⟩)

theorem zone_cut (E : α → Finset β) (G : Finset α) (U : Finset β) (e : α) :
    zone E (G \ {e}) U = zone E G U \ {e} := by
  ext f
  simp only [zone,mem_filter,mem_sdiff,and_assoc]
  exact and_congr_right fun _ => and_comm

end Sauer.Roots
