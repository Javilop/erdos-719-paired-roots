import RaizSparse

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

variable {f : β × β → β} {H J' Y' : Finset (β × β)} {R S : Finset β}


theorem View.right_cut (v : View E G B D Z W K I R S)
    (sub : rows E G D Z ⊆ K) (h : Graph E G B D) (z' : Branches E G D Z)
    (u : E e ⊆ Z) (sp : Sparse E (G \ {e}) Z) :
    Strong E (zone E G S \ {e}) 0 := by
  classical
  rw [← zone_cut]
  let T' := D.filter (Protected E G S D)
  refine protected_bipartite (D := D) (T := T') (filter_subset _ _) ?_ ?_
  · intro x r'
    exact (mem_filter.mp r').2.cut (u.trans z'.inside)
  have q : G \ {e} ⊆ G := sdiff_subset
  apply (h.sub q).bipartite
  intro C t c
  have k := c.mono q
  have inside := v.best.high_cycle h ((t.trans sdiff_subset).trans v.side) k
  obtain ⟨x,i,y,b,o,u',d⟩ := sp.consecutive (h.sub q) c
  obtain ⟨F,n,l,_⟩ := z'.row inside k i o b u' (near_mono_graph q _ d)
  obtain ⟨w,m,p'⟩ := v.right _ (sub n)
  exact (mem_sdiff.mp (t (l m))).2 (mem_filter.mpr ⟨inside (l m),p'⟩)

theorem sparse_erase_end (h : Graph E G B D) (sp : Sparse E (G \ {e}) Z)
    (ex : x ∈ E e) : Sparse E G (Z.erase x) := by
  intro y i z j g
  obtain ⟨d,f,k,a',c⟩ := mem_near.mp g
  have w : f ≠ e := by
    intro t
    subst f
    rw [h.ends k a' c d.symm] at ex
    rcases mem_insert.mp ex with eq|eq
    · exact (mem_erase.mp i).1 eq.symm
    exact (mem_erase.mp j).1 (mem_singleton.mp eq).symm
  exact sp y (mem_erase.mp i).2 z (mem_erase.mp j).2
    (mem_near.mpr ⟨d,f,mem_sdiff.mpr ⟨k,fun z => w (mem_singleton.mp z)⟩,a',c⟩)

omit [DecidableEq α] in
theorem View.right_protected (v : View E G B D Z W K I R S)
    (sub : rows E G D Z ⊆ K) (h : Graph E G B D) (z' : Branches E G D Z)
    (one : {x} ∈ K) (sp : Sparse E G (Z.erase x)) :
    Strong E (zone E G S) 0 := by
  obtain ⟨z,j,d⟩ := v.right _ one
  rw [mem_singleton.mp j] at d
  have u : Strong E (zone E G ((S \ ∅) \ ∅)) 0 := by
    apply v.best.residual h v.side (empty_subset _) (empty_subset _)
    intro C g _ _ c
    by_cases k : x ∈ C
    · exact ⟨x,k,d⟩
    obtain ⟨y,i,w,t,p',q,h'⟩ := sp.consecutive h c
    obtain ⟨F,r',m,_⟩ := z'.row g c i
      (fun l => p' (mem_erase.mpr ⟨fun eq => k (eq ▸ i),l⟩)) t
      (fun l => q (mem_erase.mpr ⟨fun eq => k (eq ▸ t),l⟩)) h'
    obtain ⟨a',b',d'⟩ := v.right _ (sub r')
    exact ⟨_,m b',d'⟩
  simpa using u

end Sauer.Roots
