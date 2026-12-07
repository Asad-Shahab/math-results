import AfterM20d
import NonedgePoor20
namespace WrittenOnTheWall384b.Reduction
set_option maxHeartbeats 600000

theorem last_roots_empty20 {r} (range : r=8 ∨ r=9) : ¬LastRoot20 r:=by
  rintro ⟨pk,qk,G,R,cu,bad,two,s0,_⟩
  have lo : 8≤r:=by omega
  have up : r≤11:=by omega
  have one:=sole20 R cu bad (by omega) up;obtain ⟨x,t,b,c,F⟩:=one_names20 R one
  obtain ⟨a,top⟩:=richest_one20 R cu F bad (by omega) up (Or.inl lo)
  obtain ⟨W,D⟩:=final_freeze20 R F bad (by omega) top
  have price j (hj : j<r) (qj : quiet19 r G (role19 r G) j=true) : triangleAt (2*r+2) G (r+1+j)≤r+4:=by
    have p:=strict_two20 (e:=5) R F bad (by omega) two D hj qj (by decide) (one_edges20 R F bad (by omega) hj qj).1;omega
  have first:=cap_for20 (k:=r+4) R F D bad (by omega) (by omega) (by omega) (by omega) price
  change (r-1+headMass20 (role19 r G))+(r-contactCount19 r G (role19 r G))≤r+4-1+card (r+1) W at first
  rw [s0,two] at first;have wsize:=D.size
  have eight : r=8:=by omega
  by_cases water : ∃ j,j<r ∧ poor20 r G j
  · obtain ⟨p,hp,pp⟩:=water
    obtain ⟨v,z,P⟩:=poor_pair20 R F cu bad lo up two hp pp
    cases ed : G v z
    · exact nonedge_poor20 R F bad lo P two s0 ed
    · have last:=cap_for20 (k:=r+3) R F P.freeze bad (by omega) (by omega) (by omega) (by omega) (fun j hj qj=>by
        have cap:=edge_poor_cap20 R F bad (by omega) P ed hj qj
        have cut:=strict_two20 R F bad (by omega) two P.freeze hj qj (by decide : 4≤4) cap
        omega)
      change (r-1+headMass20 (role19 r G))+(r-contactCount19 r G (role19 r G))≤r+3-1+card (r+1) (G (r+1+p)) at last
      rw [s0,two] at last;have sz:=P.freeze.size;omega
  · have sm:=D.absent water;omega

theorem original_graffiti384b : Conjecture:=by
  apply original_iff_after_m20d.mpr
  intro _ _ _ _ _ _ _ _ _ _ _ range _ _ witness
  exact False.elim (last_roots_empty20 range witness)

theorem catalogue_graffiti384b : CatalogueBound15:=catalogue_iff_original15.mpr original_graffiti384b

#print original_graffiti384b
#print CatalogueBound15
#print WrittenOnTheWall384b.Conjecture
#print axioms catalogue_graffiti384b
#print axioms original_graffiti384b
#print axioms last_roots_empty20
end WrittenOnTheWall384b.Reduction
