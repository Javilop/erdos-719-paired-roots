import RaizBox

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}
variable {r : Finset β → Bool → β} {p : Finset β → Bool}
variable {K : Finset (Finset β)} {i j : β × β}
variable {a : β × β → Finset β} {s : β × β → Bool} {T : Finset (β × β)}


/-- A position in a row of two has the other endpoint and a single
branch vertex as its only high neighbours. -/
def Shape (E : α → Finset β) (G : Finset α) (D Z U : Finset β) : Prop :=
  ∀ x ∈ U, ∀ y ∈ U, x ≠ y →
    y ∈ near E G x ∧ ∃ c ∈ Z, near E G x ∩ D = {y,c}

structure Scheme (E : α → Finset β) (G : Finset α) (D Z : Finset β)
    (K : Finset (Finset β)) : Prop where
  groups : Groups id K
  active : ∀ F ∈ K, F ⊆ flex E G D
  shape : ∀ F ∈ K, F.card = 2 → Shape E G D Z F
  inner : ∀ F ∈ K, F.card = 2 → Disjoint F Z

omit [DecidableEq α] in
theorem Scheme.pivot (sch : Scheme E G D Z K) (w : Layout E G B D I r a s)
    (b : Best E G B D I) (h : Graph E G B D)
    (l : Selection (marks E G I) (B \ I) r) (clean : Clean E G) :
    Pivot (tickets E G D I) K a s (fun i => i.2 ∉ D) := by
  intro F g card V v' _ i it j jt d m n
  have t := ticket (sch.active F g) it
  have c := ticket (sch.active V v') jt
  obtain ⟨eq,u,v0,alt⟩ := w.repeat_index b h l t c d m n
  refine ⟨?_,alt.imp And.left And.right⟩
  intro same
  subst V
  obtain ⟨size,inj⟩ := tickets_pair (sch.active _ g) (sch.groups.live _ g) card
  have adj := (sch.shape F g size _ (mem_tickets.mp it).1 _ (mem_tickets.mp jt).1
    (fun z => d (inj it jt z))).1
  rcases alt with ⟨x,y⟩|⟨x,y⟩
  · exact Ticket.no_loop b h l clean t c x y eq u v0 adj
  exact Ticket.no_loop b h l clean c t y x eq v0 u (near_symm adj)

omit [DecidableEq α] in
theorem Branches.terminal (z' : Branches E G D Z) (k : C ⊆ D) (c : OddCycle E G C)
    (u : U ∈ corridors E G D Z) (m : U ⊆ C) (size : U.card = 2)
    (i : x ∈ U) (j : y ∈ U) (d : x ≠ y) (adj : y ∈ near E G x) :
    ∃ c ∈ Z, near E G x ∩ D = {y,c} := by
  obtain ⟨⟨q,_,rfl⟩,_⟩ := mem_corridors.mp u
  obtain ⟨_,out,link⟩ := mem_corridor.mp i
  obtain ⟨w,o,r,f,l,b,v0⟩ := c.through (m i)
  have ex : ∃ t ∈ C, t ≠ y ∧ t ∈ near E G x := by
    by_cases z : w = y
    · exact ⟨_,f,fun q' => l (z.trans q'.symm),v0⟩
    exact ⟨_,o,z,b⟩
  obtain ⟨v,p,ne,t⟩ := ex
  have zz : v ∈ Z := by
    by_contra vout
    have r : v ∈ corridor E G D Z q := mem_corridor.mpr
      ⟨z'.flexible k c p vout,vout,link.trans (z'.link (k (m i)) out (k p) vout t)⟩
    rw [two_only size.le i j d] at r
    exact ne (mem_singleton.mp ((mem_insert.mp r).resolve_left (mem_near.mp t).1))
  exact ⟨_,zz,two_only (z'.bound _ k c _ (m i) out)
    (mem_inter.mpr ⟨adj,k (m j)⟩) (mem_inter.mpr ⟨t,k p⟩) ne.symm⟩

end Sauer.Roots
