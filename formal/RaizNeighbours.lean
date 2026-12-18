import RaizEnds

set_option autoImplicit false
open Finset
namespace Sauer.Roots
open Sauer.Light
variable {α β : Type*} [DecidableEq α] [DecidableEq β]
variable {E : α → Finset β} {G P Q N : Finset α} {A U V W C D : Finset β} {d t : ℕ}

variable {B I J X Y Z L : Finset β} {x y z u v : β} {e : α}

/-- Theorem 1 for two adjacent branch vertices. Z is the row E e
consisting of those endpoints. -/
theorem adjacent_branches (h : Graph E G B D) (g : e ∈ G)
    (a : Branches E G D (E e)) : Weak E G 0 := by
  let : Nonempty α := ⟨e⟩
  let : Nonempty β := by obtain ⟨x,_⟩ := h.live e g; exact ⟨x⟩
  by_cases k : ∃ t ∈ E e, t ∈ flex E G D
  · obtain ⟨x,m,v⟩ := k
    obtain ⟨j,l⟩ := add_singleton v m
    obtain ⟨I,U,V,b,u,w,r,s,t,_⟩ := orientations h j l
    have d := subset_insert ({x} : Finset β) (corridors E G D (E e))
    obtain ⟨y,i,o⟩ := t.second_side {x} (mem_insert_self _ _)
    have p : Protected E G V D x := (mem_singleton.mp i) ▸ o
    exact adjacent_protected r s h.live g (h.pairs e g)
      (a.left_paid h b u t d) (a.right_protected h b w t d (h.pairs e g) m p)
  obtain ⟨I,U,V,b,u,w,r,s,t,f⟩ := orientations h (corridor_groups E G D (E e))
    (fun _ i => corridor_sub i)
  have eu : e ∈ zone E G U :=
    mem_filter.mpr ⟨g,fun x j => f x (a.inside j) (fun d => k ⟨x,j,d⟩)⟩
  exact adjacent r s eu (h.pairs e g) (a.left_paid h b u t Subset.rfl)
    (a.right_cut h b w t Subset.rfl g)

end Sauer.Roots
