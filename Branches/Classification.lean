import Branches.Pair

namespace Branches
open Near

theorem cover {n m a k : Nat} (e : n = 2^a*m) (h : OmegaLE m k) : OmegaLE n (k+1) := by
  obtain ⟨ps,hs,hc⟩ := h
  refine ⟨2::ps,by simp [hs],fun p pp dp => ?_⟩
  rw [e] at dp
  rcases pp.2 _ _ dp with d|d
  · exact List.mem_cons.mpr (.inl (pp.eq_of_dvd primeTwo (prime_of_power pp d)))
  exact List.mem_cons_of_mem _ (hc _ pp d)

private theorem twoBases {n m a : Nat} (e : n = 2^a*m) (ha : 0 < a) (ho : ¬ 2 ∣ m)
    (k : OmegaEq n 3) :
    ∃ x y b c, Prime x ∧ Prime y ∧ x ≠ y ∧ 0 < b ∧ 0 < c ∧ m=x^b*y^c ∧
      IsSigma m (geom x b * geom y c) := by
  have lim : OmegaLE m 2 := by
    obtain ⟨ps,l,f⟩ := k.1
    have h2 := f 2 primeTwo (by rw [e];exact Nat.dvd_mul_right_of_dvd (head_dvd ha) _)
    refine ⟨ps.erase 2,by rw [List.length_erase_of_mem h2];omega,fun p pp dp => ?_⟩
    apply (List.mem_erase_of_ne (show p ≠ 2 by intro h;exact ho (h ▸ dp))).mpr
    exact f p pp (by rw [e];exact Nat.dvd_mul_left_of_dvd dp _)
  have pm : 0 < m := by omega
  obtain ⟨s,hs⟩ := sigma_exists pm
  obtain ⟨l,g,hv,v,u⟩ := factor pm hs lim
  have h := k.2 _ (cover e (v ▸ omega_good g : OmegaLE m l.length))
  match l with
  | [(x,b),(y,c)] =>
    have t := g.2 (x,b) (by simp)
    have w := g.2 (y,c) (by simp)
    have ne := g.1
    simp at ne
    refine ⟨x,y,b,c,t.1,w.1,ne,t.2,w.2,?_,?_⟩
    · simpa [val] using v.symm
    · rw [← u] at hs
      simpa [sig] using hs
  | [] | [_] | _::_::_::_ => simp at h hv

/-- A witness with three distinct prime factors and a large short quotient
must come from the simultaneous Mersenne and Wagstaff prime construction. -/
theorem necessity {n d a m : Nat} (w : Witness n d) (k : OmegaEq n 3)
    (e : n=2^a*m) (o : ¬ 2 ∣ m) (lo : 2048 ≤ n/d) (hi : n/d ≤ 2^a) :
    (∃ j : Nat, n/d = 2^j) ∧ 2^a = 8*(2*(n/d))^2 ∧
      ∃ x y, Pair (2*(n/d)) x y ∧ m=x*y ∧ d=16*(2*(n/d))*(x*y) := by
  have ha : 0 < a := by cases a with
                        | zero => simp at hi;omega
                        | succ => omega
  have p2 : ∃ j : Nat, n/d = 2^j := by
    rcases short_classification w e o hi with t|t
    · exact t
    have lm : OmegaLE m 1 := ⟨[m],by simp,fun p pp pd =>
      by simp [pp.eq_of_dvd t.1 pd]⟩
    have := k.2 _ (cover e lm)
    omega
  obtain ⟨j,hj⟩ := p2
  obtain ⟨s,es⟩ := Nat.exists_eq_add_of_le (powCompare (hj ▸ hi : 2^j ≤ 2^a))
  have et : 2^a = (n/d)*2^s := by rw [hj,es,Nat.pow_add]
  have ed : d = 2^s*m := by
    apply Nat.mul_left_cancel (show 0 < n/d by omega)
    rw [Nat.mul_comm (n/d) d,Nat.mul_div_cancel' w.2.2.1,← Nat.mul_assoc,← et,← e]
  have hR : 2*(n/d)=2^(j+1) := by rw [hj,Nat.pow_succ']
  obtain ⟨x,y,b,c,px,py,_,hb,hc,em,sg⟩ := twoBases e ha o k
  have dx : x ∣ m := by rw [em]; exact Nat.dvd_mul_right_of_dvd (head_dvd hb) _
  have dy : y ∣ m := by rw [em]; exact Nat.dvd_mul_left_of_dvd (head_dvd hc) _
  have no : ¬ (2^(j+1)+1) ∣ m := by
    intro hd
    rw [← hR] at hd
    have ov := Nat.not_coprime_of_dvd_of_dvd (show 1 < 2*(n/d)+1 by omega)
      (show 2*(n/d)+1 ∣ n from Nat.dvd_trans (Nat.dvd_mul_left_of_dvd hd (2^a)) (show 2^a*m ∣ n by rw [← e];exact Nat.dvd_refl _)) (Nat.dvd_refl _)
    have := ((overlap_iff w e o hi).mp ov).1
    omega
  have g : geom 2 a+1 = 2^(j+1)*2^s := by
    have := geom_id 2 a (by decide)
    rw [← hR,Nat.mul_assoc,← et];omega
  have eq : geom 2 a*(geom x b * geom y c) = 2^s*(2^(j+1)+1)*(x^b*y^c) := by
    have hh := sigma_mul_power a primeTwo o sg
    rw [← e] at hh
    rw [← em,← hR,hh.unique w.2.2.2]
    conv => lhs; rw [e,et,ed]
    grind
  obtain ⟨ts,rfl,rfl,u⟩ := pair_arithmetic (by omega) g px py
    (fun t => o (Nat.dvd_trans t dx)) (fun t => o (Nat.dvd_trans t dy))
    (fun t => no (t ▸ dx)) (fun t => no (t ▸ dy)) hb hc eq
  rw [← hR] at ts u
  rw [Nat.pow_one,Nat.pow_one] at em
  refine ⟨⟨j,hj⟩,by rw [et,ts]; grind,?_⟩
  rw [ts] at ed
  rcases u with t|t
  · exact ⟨x,y,t,em,by rw [em] at ed; exact ed⟩
  exact ⟨y,x,t,by rw [em,Nat.mul_comm],by rw [em,Nat.mul_comm x y] at ed; exact ed⟩

/-- The explicit family is due to Li and Liao. -/
theorem construction {R x y h : Nat} (hr : 4096 ≤ R) (er : R = 2^h) (p : Pair R x y) :
    let n := 8*R^2*(x*y)
    let d := 16*R*(x*y)
    Witness n d ∧ OmegaEq n 3 ∧ 2*(n/d)=R ∧
      ∃ a m, n=2^a*m ∧ ¬2 ∣ m ∧ n/d ≤ 2^a := by
  obtain ⟨px,py,ex,ey⟩ := p
  have nx : x ≠ 2 := by omega
  have ny : y ≠ 2 := by omega
  have ox : ¬ 2 ∣ x := fun e => nx (primeTwo.eq_of_dvd px e).symm
  have oy : ¬ 2 ∣ y := fun e => ny (primeTwo.eq_of_dvd py e).symm
  have ne : x ≠ y := by omega
  have odd : ¬ 2 ∣ x*y := fun e => (primeTwo.2 _ _ e).elim ox oy
  have ee : 8*R^2=2^(3+h*2) := by rw [Nat.pow_add,Nat.pow_mul,← er]
  let a := 3+h*2
  let n := 8*R^2*(x*y)
  let d := 16*R*(x*y)
  have hp := Nat.mul_pos (show 0 < x by omega) (show 0 < y by omega)
  have dp : 0 < d := Nat.mul_pos (by omega) hp
  have ev : 2 ∣ R := by rw [er]; exact head_dvd (by cases h <;> simp_all)
  have nd : n = d*(R/2) := by
    unfold n d
    have z : R = 2*(R/2) := by omega
    conv => lhs; rw [Nat.pow_two]; arg 1; arg 2; arg 2; rw [z]
    grind
  have dv : d ∣ n := ⟨R/2,nd⟩
  have ed : n/d = R/2 := Nat.mul_left_cancel dp ((Nat.mul_div_cancel' dv).trans nd)
  have en : n = 2^a*(x*y) := by unfold n; rw [ee]
  have good : Good [(x,1),(y,1)] := by simp [Good,ne,px,py]
  have sg : IsSigma (x*y) ((x+1)*(y+1)) := by
    simpa [sig,val,geomSucc,Nat.add_comm] using sigma_good good
  have gm : geom 2 a = 3*x*y := by
    have eg := geom_id 2 a (by decide)
    change geom 2 a * (2-1) + 1 = 2^a*2 at eg
    rw [← ee] at eg
    have ez : 3*x*y+1=8*R^2*2 := by
      rw [Nat.mul_right_comm 3 x y,← ey,← show (x+1)^2=8*R^2*2 by rw [ex];grind]
      grind
    omega
  have dn : d < n := by
    rw [nd]; simpa using Nat.mul_lt_mul_of_pos_left (by omega : 1 < R/2) dp
  refine ⟨⟨dp,dn,dv,?_⟩,⟨cover en (k := 2) ?_,?_⟩,by change 2*(n/d)=R;rw [ed];omega,⟨a,x*y,en,odd,?_⟩⟩
  · have s := sigma_mul_power a primeTwo odd sg
    rw [← en,gm] at s
    have e1 : 3*((x+1)*(y+1)) = 16*R^2+16*R := by
      rw [show 3*((x+1)*(y+1))=(x+1)*(3*y+3) by grind,← ey,
        show x+2+3=x+1+4 by omega,ex]; grind
    have e2 : 3*x*y*((x+1)*(y+1)) = 2*n+d := by
      rw [show 3*x*y*((x+1)*(y+1))=3*((x+1)*(y+1))*(x*y) by ac_rfl,e1]
      unfold n d;grind
    rw [e2] at s;exact s
  · simpa [val] using omega_good good
  · rintro j ⟨ps,l,f⟩
    have sub : [2,x,y] ⊆ ps := by
      intro z hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl|rfl|rfl
      · exact f 2 primeTwo (Nat.dvd_mul_right_of_dvd (Nat.dvd_mul_right_of_dvd (by decide : 2 ∣ 8) _) _)
      · exact f _ px (by exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right _ _) _)
      · exact f _ py (by exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left _ _) _)
    exact Nat.le_trans ((show [2,x,y].Nodup by simp [Ne.symm nx,Ne.symm ny,ne]).length_le_of_subset sub) l
  · have := Nat.le_pow (a := R) (by decide : 0 < 2)
    change n/d ≤ 2^(3+h*2)
    rw [← ee];omega

end Branches
