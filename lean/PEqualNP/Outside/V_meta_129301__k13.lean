import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_129301__k13
open PEqualNP.CircuitLowerBounds
section
open List
abbrev B:=Bool
abbrev L:=List
abbrev LN:=L Nat
abbrev N3:=Nat×Nat×Nat
abbrev N4:=Nat×Nat×Nat×Nat
abbrev a3:=BitVec 64
abbrev a4:=Fin 64
abbrev G3 (g:Gate):Prop:=g.op ∈ ({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)
abbrev F2 (g:Gate):Prop:=G3 g/\g.inputs.length<=2
def a5:a3:=0
def a6:a3:=BitVec.allOnes 64
def a7 (a:a3):a3:= ~~~a
def a8 (d:Nat) (a b:a3):a3:=if d=0 then a&&&b else if d=1 then a|||b else if d=2 then a&&& ~~~b else ~~~a&&&b
def a9 (a:a3):Prop:=a≠a5/\a≠a6
def b1 (d:Nat):Nat:=if d=2 then 3 else if d=3 then 2 else d
def b2 {t} (s:B) (x:t) (l:L t):L t:=if s then x::l else l
theorem be {a b}:Nat.beq a b=true->a=b:=Nat.eq_of_beq_eq_true
theorem bf:(false=true)=False:=by decide
theorem ba {a b}:((a&&b)=true)=(a=true/\b=true):=Bool.and_eq_true a b
theorem bo {a b}:((a||b)=true)=(a=true\/b=true):=Bool.or_eq_true a b
theorem bn {a}:((!a)=true)=(a=false):=Bool.not_eq_true' a
theorem bl {a b}:(Nat.blt a b=true)=(a<b):=Nat.blt_eq
theorem bz (i):(0:Nat).testBit i=false:=Nat.zero_testBit i
theorem gd {t} (l:L t) (i:Nat) (d:t):l.getD i d=l[i]?.getD d:=getD_eq_getElem?_getD
theorem eqb {a b:Nat} (h:∀ i,a.testBit i=b.testBit i):a=b:=Nat.eq_of_testBit_eq h
theorem mc {t} {a b:t} {l:L t}:a ∈ b::l↔a=b\/a ∈ l:=mem_cons
theorem mm {t u} {f:t->u} {l:L t} {b:u}:b ∈ l.map f↔∃ a ∈ l,f a=b:=mem_map
theorem ms {t} {a b:t}:a ∈ [b]↔a=b:=mem_singleton
theorem ma {t} {a:t} {s r:L t}:a ∈ s++r↔a ∈ s\/a ∈ r:=mem_append
theorem nc {t} {a:t} {l:L t}:(a::l).Nodup↔a ∉ l/\l.Nodup:=nodup_cons
theorem ae {t} {p:t->B} {l:L t}:l.all p=true↔∀ x ∈ l,p x=true:=all_eq_true
theorem an {t} {p:t->B} {l:L t}:l.any p=true↔∃ x ∈ l,p x=true:=any_eq_true
theorem m3m {t u} {f:t->u} {a:t} {l:L t} (h:a ∈ l):f a ∈ l.map f:=mem_map_of_mem h
theorem lc {t} (a:t) (l:L t):(a::l).length=l.length+1:=rfl
theorem mp {t u} (f:t->u) (a:t) (l:L t):(a::l).map f=f a::l.map f:=rfl
theorem bct {t} (a b:t):(bif true then a else b)=a:=rfl
theorem bcf {t} (a b:t):(bif false then a else b)=b:=rfl
theorem bta (a:B):(true&&a)=a:=Bool.true_and a
theorem bfa (a:B):(false&&a)=false:=Bool.false_and a
theorem bat (a:B):(a&&true)=a:=Bool.and_true a
theorem baf (a:B):(a&&false)=false:=Bool.and_false a
theorem bfo (a:B):(false||a)=a:=Bool.false_or a
theorem bof (a:B):(a||false)=a:=Bool.or_false a
theorem bnt:(!true)=false:=rfl
theorem bnf:(!false)=true:=rfl
theorem m2o (n:Nat):n%2=0\/n%2=1:=Nat.mod_two_eq_zero_or_one n
theorem pl {a b:Nat} (h:a<=b):2^a<=2^b:=Nat.pow_le_pow_right (by decide) h
theorem dt:decide True=true:=rfl
theorem df:decide False=false:=rfl
theorem it_ {t} (a b:t):(if True then a else b)=a:=ite_true a b
theorem if_ {t} (a b:t):(if False then a else b)=b:=ite_false a b
theorem cm {t} [BEq t] [LawfulBEq t] {l:L t} {a:t}:l.contains a=decide (a ∈ l):=by simp only [contains_eq_mem]
theorem bq {t} [BEq t] [LawfulBEq t] {a b:t}:(a==b)=true↔a=b:=beq_iff_eq
theorem a0s {s t:LN} (p:s.Perm t):s.sum=t.sum:=by
 induction p with | nil=>rfl | cons _ _ h=>simp only [sum_cons,h] | swap=>simp only [sum_cons];omega | trans _ _ a b=>exact a.trans b
theorem a0l {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->(∀ x ∈ s,x ∈ r)->s.length<=r.length
 | [],_,_,_=>Nat.zero_le _
 | x::_,r,d,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have h1:=(perm_cons_erase (u x (.head _))).length_eq
  have h2:=a0l nx fun y h=>(mem_erase_of_ne fun e:y=x=>hx (e▸h)).mpr (u y (.tail _ h));simp only [lc] at h1 ⊢;omega
theorem a0 {t} [BEq t] [LawfulBEq t]:∀ {s r:L t},s.Nodup->s.length=r.length->(∀ x ∈ s,x ∈ r)->s.Perm r
 | [],[],_,_,_=>.nil
 | [],_::_,_,h,_=>by cases h
 | x::_,r,d,l,u=>by
  obtain ⟨hx,nx⟩:=nc.mp d;have p:=(perm_cons_erase (u x (.head _))).symm;have h:=p.length_eq
  exact (Perm.cons x (a0 nx (by simp only [lc] at l h;omega) fun y hy=>(mem_erase_of_ne fun e:y=x=>hx (e▸hy)).mpr (u y (.tail _ hy)))).trans p
theorem a2 {t u} {f:t->u}:∀ {l:L t},l.Nodup->(∀ x ∈ l,∀ y ∈ l,f x=f y->x=y)->(l.map f).Nodup
 | [],_,_=>.nil
 | x::_,d,j=>by
  obtain ⟨hx,nx⟩:=nc.mp d
  exact nc.mpr ⟨fun m=>by obtain ⟨y,h,e⟩:=mm.mp m;exact hx (j y (.tail _ h) x (.head _) e▸h),a2 nx fun a ha b hb=>j a (.tail _ ha) b (.tail _ hb)⟩
theorem a1 {t} [BEq t] [LawfulBEq t] {U:L t} {a b:t} (d:U.Nodup) (e:a≠b):
  let r:=(U.erase a).erase b
  (b2 (U.contains a) a (b2 (U.contains b) b r)).Perm U/\a ∉ r/\b ∉ r/\r.Nodup:=by
 intro r
 have pe:∀ (V:L t) (x:t),(b2 (V.contains x) x (V.erase x)).Perm V:=fun V x=>by
  cases h:V.contains x
  · rw [show b2 false x (V.erase x)=V.erase x from rfl,erase_of_not_mem (by simp only [cm,decide_eq_false_iff_not] at h;exact h)]
  · exact (perm_cons_erase (by simp only [cm,decide_eq_true_eq] at h;exact h)).symm
 have p:(b2 (U.contains b) b r).Perm (U.erase a):=(show U.contains b=(U.erase a).contains b by simp only [cm,mem_erase_of_ne e.symm])▸pe (U.erase a) b
 exact ⟨(by cases U.contains a;exact p;exact .cons a p:(b2 _ a _).Perm _).trans (pe U a),fun h=>d.not_mem_erase (mem_of_mem_erase h),(d.erase a).not_mem_erase,(d.erase a).erase b⟩
theorem b4 {d:Nat} (h:d<4):d=0\/d=1\/d=2\/d=3:=by omega
theorem b5 {d:Nat} (h:d<4) (a b:a3):a8 d a b=a8 (b1 d) b a:=by rcases b4 h with rfl | rfl | rfl | rfl<;>simp only [a8,b1,Nat.reduceEqDiff,if_,it_,BitVec.and_comm,BitVec.or_comm]
def b3 (T:a3):Nat->L a3->Prop
 | 0,S=>S.Perm [T]/\a9 T
 | k+1,S=>∃ (a b:a3) (r:L a3) (d:Nat) (ja jb:B),d<4/\(a::b::r).Perm S/\a9 a/\a9 b/\a≠b/\a8 d a b ∉ S/\a ∉ r/\b ∉ r/\r.Nodup/\b3 T k (a8 d a b::b2 ja a (b2 jb b r))
theorem b7 {T k S S'} (p:S.Perm S') (h:b3 T k S):b3 T k S':=by
 cases k with | zero=>exact ⟨p.symm.trans h.1,h.2⟩ | succ=>obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,f,x,y,n,tl⟩:=h;exact ⟨a,b,r,d,u,v,hd,hp.trans p,ha,hb,e,fun m=>f (p.mem_iff.mpr m),x,y,n,tl⟩
theorem b8 {T k S} (h:b3 T k S):S.Nodup:=by
 cases k with | zero=>exact h.1.nodup_iff.mpr (nc.mpr ⟨not_mem_nil,.nil⟩) | succ=>obtain ⟨_,_,_,_,_,_,_,p,_,_,e,_,x,y,n,_⟩:=h;exact p.nodup_iff.mp (nc.mpr ⟨fun m=>(mc.mp m).elim e x,nc.mpr ⟨y,n⟩⟩)
theorem h6 {t} {k:B} {x a:t} {xs} (h:x ∈ b2 k a xs):x=a\/x ∈ xs:=by cases k;exact .inr h;exact mc.mp h
theorem b9 {T k S} (h:b3 T k S):∀ x ∈ S,a9 x:=by
 induction k generalizing S with
 | zero=>intro x hx;rw [ms.mp (h.1.mem_iff.mp hx)];exact h.2
 | succ _ ih=>
  obtain ⟨_,_,_,_,u,v,_,p,ha,hb,_,_,_,_,_,tl⟩:=h;intro x hx
  rcases mc.mp (p.mem_iff.mpr hx) with rfl | hx;exact ha;rcases mc.mp hx with rfl | hx;exact hb
  exact ih tl x (.tail _ (by cases u<;>cases v<;>first | exact hx | exact .tail _ hx | exact .tail _ (.tail _ hx)))
theorem c0 {T k S} (h:b3 T k S):S.length<=k+1:=by
 induction k generalizing S with
 | zero=>rw [h.1.length_eq];exact Nat.le_refl 1
 | succ _ ih=>obtain ⟨_,_,_,_,u,v,_,p,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;have h2:=p.length_eq;cases u<;>cases v<;>simp only [b2,bf,if_,it_,lc] at h1 h2 ⊢<;>omega
def c1 (i:a4) (a:a3):B:=a.getLsbD i.val
theorem c2 (i):c1 i a5=false:=bz _
theorem c3 (i):c1 i a6=true:=by simp only [c1,a6,BitVec.getLsbD_allOnes,i.isLt,dt]
theorem c4 (i) (a:a3):c1 i (a7 a)= !(c1 i a):=by simp only [c1,a7,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c5 (i d) (a b:a3):c1 i (a8 d a b)=(if d=0 then c1 i a&&c1 i b else if d=1 then c1 i a||c1 i b else if d=2 then c1 i a&& !(c1 i b) else !(c1 i a)&&c1 i b):=by
 unfold a8;split;exact BitVec.getLsbD_and ..;split;exact BitVec.getLsbD_or ..;split<;>simp only [c1,BitVec.getLsbD_and,BitVec.getLsbD_not,i.isLt,dt,bta]
theorem c6 {a b:a3} (h:∀ i,c1 i a=c1 i b):a=b:=BitVec.eq_of_getLsbD_eq fun j hj=>h ⟨j,hj⟩
def c7 (a:a3):a3:=if c1 0 a then a7 a else a
theorem d1 (a:a3):c7 (a7 a)=c7 a:=by cases h:c1 0 a<;>simp only [c7,c4,h,bnf,bnt,bf,it_,if_];exact BitVec.not_not
def d4 (d:B) (a b:a3):=if d then a|||b else a&&&b
theorem d5 (i) (d:B) (a b:a3):c1 i (d4 d a b)=(if d then c1 i a||c1 i b else c1 i a&&c1 i b):=by cases d;exact BitVec.getLsbD_and ..;exact BitVec.getLsbD_or ..
def d7 (w:L a3) (g:Gate):a3:=let xs:=g.inputs.map (w.getD · a5);match g.op with | .and=>xs.foldr (d4 false) a6 | .or=>xs.foldr (d4 true) a5 | .not=>a7 (xs.headD a5) | _=>a5
def d8:L Gate->L a3->L a3 | [],w=>w | g::gs,w=>d8 gs (w++[d7 w g])
def d9 (w:L a3) (v:a3):Prop:=v ∈ w\/¬a9 v
def e0 (w:L a3) (v:a3):Prop:=d9 w (c7 v)
def e1 (w:L a3) (z:a3):Prop:=∃ d a b,d<4/\a ∈ w/\b ∈ w/\a9 a/\a9 b/\a≠b/\z=a8 d a b
theorem e5 {w a b} (d:B) (ha:e0 w a) (hb:e0 w b):e0 w (d4 d a b)\/e1 w (c7 (d4 d a b)):=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\c7 (d4 d a b)=a8 e (c7 a) (c7 b):=⟨if d then (if c1 0 a then (if c1 0 b then 0 else 2) else (if c1 0 b then 3 else 1)) else (if c1 0 a then (if c1 0 b then 1 else 3) else (if c1 0 b then 2 else 0)),by cases d<;>cases c1 0 a<;>cases c1 0 b<;>decide,c6 fun i=>by cases d<;>cases h1:c1 0 a<;>cases h2:c1 0 b<;>simp only [c7,d5,h1,h2,c5,c4,bat,baf,bof,Bool.or_true,bf,it_,if_]<;>cases c1 i a<;>cases c1 i b<;>rfl⟩
 unfold e0 at ha hb ⊢;rw [eq]
 have n1:∀ x,c7 x≠a6:=fun x h=>by have h0:c1 0 (c7 x)=false:=(by cases h1:c1 0 x<;>simp only [c7,h1,bf,if_,it_,c4,bnt]);rw [h,c3] at h0;cases h0
 have x1:=n1 a;have y1:=n1 b;generalize c7 a=x at ha x1 ⊢;generalize c7 b=y at hb y1 ⊢
 have rz:d9 w a5:=.inr (·.1 rfl)
 have mk:∀ z,(∀ i,c1 i (a8 e x y)=c1 i z)->d9 w z->d9 w (a8 e x y):=fun z h u=>(c6 h).symm▸u
 by_cases h:x=y
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk x (fun i=>?_) ha;rw [c5];cases c1 i x<;>decide) | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide)
 by_cases x0:x=a5
 · subst x;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i y<;>decide) | (refine mk y (fun i=>?_) hb;rw [c5,c2];cases c1 i y<;>decide)
 by_cases y0:y=a5
 · subst y;left;rcases b4 he with rfl | rfl | rfl | rfl<;>first | (refine mk a5 (fun i=>?_) rz;rw [c5,c2];cases c1 i x<;>decide) | (refine mk x (fun i=>?_) ha;rw [c5,c2];cases c1 i x<;>decide)
 exact .inr ⟨e,x,y,he,ha.resolve_right (· ⟨x0,x1⟩),hb.resolve_right (· ⟨y0,y1⟩),⟨x0,x1⟩,⟨y0,y1⟩,h,rfl⟩
theorem e6 {w} {v:a3} (h:v=a5\/v=a6):e0 w v:=.inr fun p=>by rcases h with rfl | rfl<;>exact p.1 (by decide)
def e8 (g:Gate):B:=match g.op with | .not=>true | _=>false
theorem f0 {T} {w:L a3} {z:a3} {k S c} (h:b3 T k S) (hz:d9 w z\/(c=1/\e1 w z)) (u:∀ a ∈ S,a ∈ w++[z]):∃ k' S',k'<=k+c/\b3 T k' S'/\∀ a ∈ S',a ∈ w:=by
 by_cases m:z ∈ S
 · by_cases hw:z ∈ w
   · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).elim id (ms.mp ·▸hw)⟩
   · rcases hz with r | ⟨rfl,d,a,b,hd,ha,hb,pa,pb,e,rfl⟩
     · exact False.elim ((r.resolve_left hw) (b9 h z m))
     · let U:=S.erase (a8 d a b);have n:=b8 h
       have hU:∀ v ∈ U,v ∈ w:=fun v hv=>(ma.mp (u v (mem_of_mem_erase hv))).resolve_right fun q=>n.not_mem_erase (ms.mp q▸hv)
       obtain ⟨p1,r1,r2,nr⟩:=a1 (n.erase _) e
       have rw':∀ v ∈ (U.erase a).erase b,v ∈ w:=fun v hv=>hU v (mem_of_mem_erase (mem_of_mem_erase hv))
       exact ⟨k+1,a::b::_,Nat.le_refl _,⟨a,b,_,d,_,_,hd,.refl _,pa,pb,e,fun q=>by rcases mc.mp q with j | q;exact hw (j.symm▸ha);rcases mc.mp q with j | q;exact hw (j.symm▸hb);exact hw (rw' _ q),r1,r2,nr,b7 ((perm_cons_erase m).trans (.cons _ p1.symm)) h⟩,fun v hv=>by rcases mc.mp hv with rfl | hv;exact ha;rcases mc.mp hv with rfl | hv;exact hb;exact rw' v hv⟩
 · exact ⟨k,S,by omega,h,fun a ha=>(ma.mp (u a ha)).resolve_right fun q=>m (ms.mp q▸ha)⟩
theorem f2 (i) (w:L a3) (j:Nat):(w.map (c1 i)).getD j false=c1 i (w.getD j a5):=by rw [gd,gd,getElem?_map];cases w[j]? with | none=>exact (c2 _).symm | some _=>rfl
theorem f4 (gs:L Gate) (i) (w:L a3) (hg:∀ g ∈ gs,G3 g):
  (d8 gs w).map (c1 i)=gs.foldl (fun (l:L B) g=>l++[g.op.eval (g.inputs.map (l.getD · false))]) (w.map (c1 i)):=by
 induction gs generalizing w with
 | nil=>rfl
 | cons g gs ih=>
  have rb:c1 i (d7 w g)=g.op.eval (g.inputs.map ((w.map (c1 i)).getD · false)):=by
   obtain ⟨o,l⟩:=g;have h:=hg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at h;simp only [d7,f2]
   rcases h with rfl | rfl | rfl
   · clear ih hg;induction l with | nil=>exact c3 _ | cons a l h=>change c1 i (d4 false _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)&&·) h
   · clear ih hg;induction l with | nil=>exact c2 _ | cons a l h=>change c1 i (d4 true _ _)=_;rw [d5];exact congrArg (c1 i (w.getD a a5)||·) h
   · cases l with | nil=>change c1 i (a7 a5)= !false;rw [c4,c2] | cons=>exact c4 _ _
  change (d8 gs (w++[d7 w g])).map _ =_;rw [ih _ fun a ha=>hg a (.tail _ ha)];simp only [foldl_cons,map_append,map_singleton,rb]
abbrev f5 (R:Type):=R->B
def f6 {R} (a:f5 R):f5 R:=(!a ·)
def f7 {R} (o:B) (a b:f5 R):f5 R:=if o then fun r=>a r||b r else fun r=>a r&&b r
def f8 {R} (d:Nat) (a b:f5 R):f5 R:=if d=0 then f7 false a b else if d=1 then f7 true a b else if d=2 then f7 false a (f6 b) else f7 false (f6 a) b
def f9 {R} (a:f5 R):Prop:=∃ b:B,a=fun _=>b
noncomputable def g0 {R} (a:f5 R):Nat:=@ite _ (f9 a) (Classical.propDecidable _) 1 0
noncomputable def g1 {R} (xs:L (f5 R)):Nat:=(xs.map g0).sum
def g2 {R} (p:L (f5 R)) (v:f5 R):Prop:=v ∈ p\/f9 v\/f6 v ∈ p
def g4 {R} (r:L (f5 R)):Nat->L (f5 R)->Prop
 | 0,b=>b=r
 | p+1,c=>∃ (o:B) (bk:L (f5 R)) (a b:f5 R),g4 r p bk/\g2 bk a/\g2 bk b/\c=f7 o a b::bk
def g5 {R} (g:f5 R):Nat->L (f5 R)->Prop
 | 0,z=>Perm [g] z
 | s+1,z=>∃ (o:Nat) (u v:B) (a b:f5 R) (r:L (f5 R)),o<4/\(a::b::r).Perm z/\g5 g s (f8 o a b::b2 u a (b2 v b r))
theorem g9 {R} (a:f5 R):f6 (f6 a)=a:=funext fun r=>Bool.not_not (a r)
theorem h1 {R} {bk:L (f5 R)} {a} (h:g2 bk a):g2 bk (f6 a):=by rcases h with h | ⟨v,rfl⟩ | h;exact .inr (.inr ((g9 a).symm▸h));exact .inr (.inl ⟨!v,rfl⟩);exact .inl h
theorem h3 {R} {bk v} (w:f5 R) (h:g2 bk v):g2 (w::bk) v:=h.imp (.tail _) (Or.imp id (.tail _))
theorem h5 {R} {bk:L (f5 R)} {d a b} (hd:d<4) (ha:g2 bk a) (hb:g2 bk b):∃ o x y,f8 d a b=f7 o x y/\g2 bk x/\g2 bk y/\g0 x=g0 a/\g0 y=g0 b:=by
 have ci:∀ z:f5 R,g0 (f6 z)=g0 z:=fun z=>by
  have e:f9 (f6 z)↔f9 z:=⟨fun ⟨v,hv⟩=>⟨!v,g9 z▸congrArg f6 hv⟩,fun ⟨v,hv⟩=>⟨!v,hv▸rfl⟩⟩
  unfold g0;by_cases h:f9 z;simp only [h,e.mpr h,it_];simp only [h,show ¬f9 (f6 z) from (h <| e.mp ·),if_]
 rcases b4 hd with rfl | rfl | rfl | rfl
 · exact ⟨false,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨true,a,b,rfl,ha,hb,rfl,rfl⟩
 · exact ⟨false,a,f6 b,rfl,ha,h1 hb,rfl,ci b⟩
 · exact ⟨false,f6 a,b,rfl,h1 ha,hb,ci a,rfl⟩
theorem h7 {R} {g:f5 R} (c:¬f9 g) {s ws} (h:g5 g s ws) (rt:L (f5 R)) {p bk} (hp:g4 rt p bk) (hs:∀ a ∈ ws,g2 bk a):
  ∃ q n,g4 rt q n/\g2 n g/\q+g1 ws<=p+s:=by
 induction s generalizing ws p bk with
 | zero=>refine ⟨p,bk,hp,hs g (h.mem_iff.mp (.head _)),?_⟩;unfold g1;rw [a0s (h.symm.map g0)];simp only [mp,map_nil,sum_cons,sum_nil,g0,c,if_];omega
 | succ s ih=>
  obtain ⟨op,u,v,a,b,r,hd,pm,tl⟩:=h
  have s':∀ w ∈ a::b::r,g2 bk w:=fun w hw=>hs w (pm.mem_iff.mp hw)
  obtain ⟨o,x,y,eq,hx,hy,cx,cy⟩:=h5 hd (s' a (.head _)) (s' b (.tail _ (.head _)))
  have ext:∃ q0 b0,g4 rt q0 b0/\g2 b0 (f7 o x y)/\(∀ w,g2 bk w->g2 b0 w)/\q0+g0 x+g0 y<=p+1+g0 (f7 o x y):=by
   by_cases cc:f9 x\/f9 y
   · refine ⟨p,bk,hp,?_,fun _ h=>h,?_⟩
     · have fc:∀ (o w:B) (z:f5 R),g2 bk z->g2 bk (f7 o (fun _=>w) z):=fun o w z hz=>by cases o<;>cases w;exact .inr (.inl ⟨false,rfl⟩);exact (show f7 false (fun _=>true) z=z from funext fun _=>bta _).symm▸hz;exact (show f7 true (fun _=>false) z=z from funext fun _=>bfo _).symm▸hz;exact .inr (.inl ⟨true,rfl⟩)
       rcases cc with ⟨w,rfl⟩ | ⟨w,rfl⟩;exact fc o w y hy;rw [show f7 o x _ =f7 o (fun _=>w) x from funext fun t=>by cases o;exact Bool.and_comm ..;exact Bool.or_comm ..];exact fc o w x hx
     · have bc:f9 x->f9 y->f9 (f7 o x y):=fun ⟨_,e1⟩ ⟨_,e2⟩=>by subst e1 e2;cases o<;>exact ⟨_,rfl⟩
       by_cases ca:f9 x<;>by_cases cb:f9 y<;>simp only [g0,ca,cb,it_,if_]<;>first | (simp only [bc ca cb,it_];omega) | omega | exact False.elim (cc.elim ca cb)
   · exact ⟨p+1,_,⟨o,bk,x,y,hp,hx,hy,rfl⟩,.inl (.head _),fun _=>h3 _,by simp only [g0,show ¬f9 x from (cc <| .inl ·),show ¬f9 y from (cc <| .inr ·),if_];omega⟩
  obtain ⟨q0,b0,hq0,hz,inc,le0⟩:=ext;rw [<-eq] at hz le0;rw [cx,cy] at le0
  obtain ⟨q,W,hW,hv,hl⟩:=ih tl hq0 fun w hw=>by rcases mc.mp hw with rfl | hh;exact hz;apply inc;apply s';rcases h6 hh with rfl | hh;exact .head _;exact .tail _ (mc.mpr (h6 hh))
  have he:g1 ws=g0 a+(g0 b+g1 r):=a0s (pm.symm.map g0)
  have mk:∀ (z:f5 R) xs k,g1 xs<=g1 (b2 k z xs):=fun _ _ k=>by cases k;exact Nat.le_refl _;exact Nat.le_add_left ..
  have:=mk a (b2 v b r) u;have:=mk b r v
  change q+(g0 (f8 op a b)+g1 (b2 u a (b2 v b r)))<=q0+s at hl;exact ⟨q,W,hW,hv,by omega⟩
def h8 (a:a3):f5 a4:=(c1 · a)
def h9 (f:f5 a4):a3:=(BitVec.ofBoolListLE (ofFn f)).cast length_ofFn
theorem j0 (f:f5 a4) (r:a4):c1 r (h9 f)=f r:=by simp only [c1,h9,BitVec.getLsbD_cast,BitVec.getLsbD_ofBoolListLE,gd,List.getElem?_ofFn,r.isLt,dite_true,Option.getD_some]
theorem j1 (v:a3):h9 (h8 v)=v:=c6 (j0 (h8 v))
theorem j4 (d:Nat) (a b:a3):h8 (a8 d a b)=f8 d (h8 a) (h8 b):=funext fun r=>by simp only [h8,c5,f8];split;rfl;split;rfl;split<;>rfl
theorem j5 {t u} (f:t->u) (d:B) (a:t) (l:L t):(b2 d a l).map f=b2 d (f a) (l.map f):=by cases d<;>rfl
theorem j6 {t} (k:B) (a:t) (l:L t) (n:l.Nodup) (h:a ∉ l):(b2 k a l).Nodup:=by cases k;exact n;exact nc.mpr ⟨h,n⟩
theorem j7 {T:a3} {k S} (h:b3 T k S):g5 (h8 T) k (S.map h8):=by
 induction k generalizing S with
 | zero=>exact h.1.symm.map h8
 | succ _ ih=>obtain ⟨a,b,r,d,u,v,hd,hp,_,_,_,_,_,_,_,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,j4] at h1;exact ⟨d,u,v,h8 a,h8 b,r.map h8,hd,hp.map h8,h1⟩
theorem k0 {bk:L (f5 a4)} {a} (h:g2 bk a):e0 ((bk.map h9).map c7) (h9 a):=by
 rcases h with m | ⟨b,rfl⟩ | m
 · exact .inl (m3m (m3m m))
 · exact e6 (by cases b;exact .inl (c6 fun i=>(j0 _ i).trans (c2 i).symm);exact .inr (c6 fun i=>(j0 _ i).trans (c3 i).symm))
 · exact .inl (by rw [<-d1,<-show h9 (f6 a)=a7 (h9 a) from c6 fun r=>by rw [j0,c4,j0];rfl];exact m3m (m3m m))
def k2 (a:a3):B:= !(c1 0 a)
theorem k3 {w:L a3} (h:w.all k2=true):w.map c7=w:=
 (map_congr_left fun a ha=>by have hw:=ae.mp h a ha;simp only [k2,bn] at hw;simp only [c7,hw,bf,if_];rfl).trans (map_id w)
theorem k5 {T k S} (h:b3 T k S) {r s:a4} (df:c1 r T≠c1 s T):∃ a ∈ S,c1 r a≠c1 s a:=by
 induction k generalizing S with
 | zero=>exact ⟨T,h.1.mem_iff.mpr (.head _),df⟩
 | succ _ ih=>
  obtain ⟨a,b,_,_,_,_,_,hp,_,_,_,_,_,_,_,tl⟩:=h;obtain ⟨v,hv,hd⟩:=ih tl
  rcases mc.mp hv with rfl | hu
  · by_cases e:c1 r a=c1 s a;exact ⟨b,hp.mem_iff.mp (.tail _ (.head _)),fun q=>hd (by rw [c5,c5,e,q])⟩;exact ⟨a,hp.mem_iff.mp (.head _),e⟩
  · refine ⟨v,hp.mem_iff.mp ?_,hd⟩;rcases h6 hu with rfl | hu;exact .head _;rcases h6 hu with rfl | hu;exact .tail _ (.head _);exact .tail _ (.tail _ hu)
def k8 (rt:L a3) (T:a3) (L:Nat):Prop:=∀ p bk,g4 (rt.map h8) p bk->g2 bk (h8 T)->L<=p
def k9 (T:a3) (c:Nat) (S:L a3):Prop:=∀ k,k<=c->¬b3 T k S
theorem m0 {T c S S'} (p:S.Perm S') (h:k9 T c S):k9 T c S':=fun k hk r=>h k hk (b7 p.symm r)
def m1 (T:a3) (rt:L a3) (a:a3):Prop:=∃ r s:a4,c1 r T≠c1 s T/\∀ v ∈ rt,v≠a->c1 r v=c1 s v
theorem m2 {rt T L} (hp:a9 T) (nT:k2 T=true) (nd:rt.Nodup) (nR:rt.all k2=true) (es:∀ a ∈ rt,m1 T rt a) (no:k9 T L rt):k8 rt T (L+1):=by
 intro p bk h ha
 have k1:∀ {p bk},g4 (rt.map h8) p bk->∀ {k S},b3 T k S->(∀ a ∈ S,a ∈ (bk.map h9).map c7)->∃ l V,l<=p+k/\b3 T l V/\∀ a ∈ V,a ∈ rt:=by
  intro p bk hp';induction p generalizing bk with
  | zero=>subst hp';intro k S r u;simp only [map_map,Function.comp_def,j1,map_id',k3 nR] at u;exact ⟨k,S,by omega,r,u⟩
  | succ p ih=>
   obtain ⟨d,b0,a,b,h0,ha',hb',rfl⟩:=hp';intro k S r u
   rw [mp,mp,show h9 (f7 d a b)=d4 d (h9 a) (h9 b) from c6 fun q=>by rw [j0,d5,j0,j0];cases d<;>rfl] at u
   obtain ⟨k',S',hk,r',s'⟩:=f0 (c:=1) r ((e5 d (k0 ha') (k0 hb')).imp id (⟨rfl,·⟩)) fun x m=>(mc.mp (u x m)).elim (fun e=>ma.mpr (.inr (ms.mpr e))) (ma.mpr <| .inl ·)
   obtain ⟨l,V,hl,hr,hs⟩:=ih h0 r' s';exact ⟨l,V,by omega,hr,hs⟩
 have hm:=k0 ha;rw [j1] at hm;unfold e0 at hm;rw [show c7 T=T by simp only [k2,bn] at nT;simp only [c7,nT,bf,if_]] at hm
 obtain ⟨k,S,hk,r,hs⟩:=k1 h (k:=0) (S:=[T]) ⟨.refl _,hp⟩ fun a ha=>ms.mp ha▸hm.resolve_right (· hp)
 have sub:∀ a ∈ rt,a ∈ S:=fun a ha=>by obtain ⟨x,y,hd,iso⟩:=es a ha;obtain ⟨v,hv,hdv⟩:=k5 r hd;by_cases e:v=a;exact e▸hv;exact False.elim (hdv (iso v (hs v hv) e))
 exact Nat.le_of_not_lt fun sm=>no k (by omega) (b7 (a0 nd (Nat.le_antisymm (a0l nd sub) (a0l (b8 r) hs)) sub).symm r)
theorem m3 {v:a3} (hv:a9 v):¬f9 (h8 v):=fun ⟨b,h⟩=>by cases b;exact hv.1 (c6 fun i=>(congrFun h i).trans (c2 i).symm);exact hv.2 (c6 fun i=>(congrFun h i).trans (c3 i).symm)
def m4 (a:Nat):a3:=BitVec.ofNat 64 a
def m5:Nat:=18446744073709551615
def m6 (w p:Nat):B:=Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem m7 (w p:Nat):m6 w p=w.testBit p:=by
 unfold m6;rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
 show (w/2^p%2==1)=(w/2^p%2!=0);rcases m2o (w/2^p) with h | h<;>rw [h]<;>rfl
def m8 (w m:Nat):B:= !(Nat.beq (Nat.land w m) 0)
def m9:Nat->Nat | 0=>12297829382473034410 | 1=>14757395258967641292 | 2=>17361641481138401520 | 3=>18374966859414961920 | 4=>18446462603027742720 | _=>18446744069414584320
def n0 (o a b:Nat):Nat:=bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
theorem n1 (r:a4) (a:Nat):c1 r (m4 a)=a.testBit r.val:=by simp only [c1,m4,BitVec.getLsbD_ofNat,r.isLt,dt,bta]
theorem n2 (a b i:Nat):(Nat.land a b).testBit i=(a.testBit i&&b.testBit i):=Nat.testBit_and ..
theorem n3 (a b i:Nat):(Nat.lor a b).testBit i=(a.testBit i||b.testBit i):=Nat.testBit_or ..
theorem n4 (a b i:Nat):(Nat.xor a b).testBit i=(a.testBit i^^b.testBit i):=Nat.testBit_xor ..
theorem n5 {a b:Nat} (h:a≠b):Nat.beq a b=false:=by cases e:Nat.beq a b;rfl;exact absurd (be e) h
theorem n6 (w p:Nat):m8 w (Nat.pow 2 p)=w.testBit p:=by
 unfold m8;cases hw:w.testBit p
 · rw [show Nat.land w (Nat.pow 2 p)=0 from eqb fun i=>by rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,bz];by_cases hi:p=i;subst hi;rw [hw];rfl;simp only [hi,df,baf]];rfl
 · rw [n5 fun hz=>by have h:=congrArg (·.testBit p) hz;rw [n2,show Nat.pow 2 p=2^p from rfl,Nat.testBit_two_pow,decide_eq_true rfl,bat,hw,bz] at h;cases h];rfl
theorem n7 (o a b:Nat):m4 (n0 o a b)=a8 o (m4 a) (m4 b):=c6 fun r=>by
 rw [c5,n1,n1,n1]
 by_cases h0:o=0;subst h0;exact Nat.testBit_and ..
 by_cases h1:o=1;subst h1;exact Nat.testBit_or ..
 by_cases h2:o=2
 · subst h2;change (Nat.xor a (Nat.land a b)).testBit r.val=_;rw [n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
 · unfold n0;rw [n5 h0,n5 h1,n5 h2];simp only [bcf,h0,h1,h2,if_,n4,n2];cases a.testBit r.val<;>cases b.testBit r.val<;>rfl
theorem o0 {a b:Nat} (ha:a<2^64) (hb:b<2^64) (h:m4 a=m4 b):a=b:=by have:=congrArg BitVec.toNat h;simpa only [m4,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] using this
def o1 (R:LN):L a3:=R.map (m4 <| m9 ·)
def LowN (u:B) (R:LN) (T L:Nat):Prop:=u=true->k8 (o1 R) (m4 T) L
def baseOK (T:Nat) (R:LN) (E:L N3):B:=decide (T<2^64)&& !(T.testBit 0)&&(E.map Prod.fst==R)&& !R.isEmpty&&decide (o1 R).Nodup&&R.all (fun i=> !((m9 i).testBit 0))&&E.all (fun e=>decide (e.2.1<64)&&decide (e.2.2<64)&&(T.testBit e.2.1!=T.testBit e.2.2)&&R.all (fun i=>i==e.1||(m9 i).testBit e.2.1==(m9 i).testBit e.2.2))
theorem o3 {T R E} (h:baseOK T R E=true):T<2^64/\k2 (m4 T)=true/\(o1 R).Nodup/\(o1 R).all k2=true/\(∀ a ∈ o1 R,m1 (m4 T) (o1 R) a)/\a9 (m4 T):=by
 simp only [baseOK,ba,decide_eq_true_eq,bq,bn,ae] at h
 obtain ⟨⟨⟨⟨⟨⟨hT,h0⟩,hE⟩,ne⟩,nd⟩,pr⟩,he⟩:=h
 have es:∀ a ∈ o1 R,m1 (m4 T) (o1 R) a:=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;rw [<-hE] at hi;obtain ⟨e,m,rfl⟩:=mm.mp hi;obtain ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩:=he e m
  refine ⟨⟨e.2.1,h1⟩,⟨e.2.2,h2⟩,fun eq=>by rw [n1,n1] at eq;simp only [eq,bne_self_eq_false,bf] at h3,fun v hv q=>?_⟩
  obtain ⟨j,hj,rfl⟩:=mm.mp hv;rw [n1,n1];have:=h4 j hj;simp only [bo,bq] at this;exact this.elim (fun h=>absurd (congrArg (m4 <| m9 ·) h) q) id
 refine ⟨hT,by have:c1 0 (m4 T)=false:=(n1 0 T).trans h0;simp only [k2,this,bnf],nd,ae.mpr fun a ha=>by obtain ⟨i,hi,rfl⟩:=mm.mp ha;have:c1 0 (m4 (m9 i))=false:=(n1 0 _).trans (pr i hi);simp only [k2,this,bnf],es,?_⟩
 cases R with | nil=>cases ne | cons i _=>obtain ⟨r,s,hd,_⟩:=es (m4 (m9 i)) (m3m (.head _));exact ⟨fun q=>hd (by rw [q,c2,c2]),fun q=>hd (by rw [q,c3,c3])⟩
theorem lowCount {u T R E K} (hB:baseOK T R E=true) (h:K+2<=R.length):LowN u R T (K+1):=fun _=>
 have b:=o3 hB;m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1 fun k hk r=>by have:=c0 r;rw [o1,length_map] at this;omega
theorem o5:∀ (i:Fin 6) (q:a4),(m9 i.val).testBit q.val=q.val.testBit i.val:=by decide+kernel
def o8 (b:B):Nat:=bif b then 1 else 0
def o9 (r:LN) (a b z:Nat) (u v:B):L a3:=m4 z::b2 u (m4 a) (b2 v (m4 b) (r.map m4))
def p0 (z:Nat) (l:LN):B:=l.any (Nat.beq · z)
def p1 (r:LN) (a b z:Nat) (u v:B):LN:=z::(bif u then a::(bif v then b::r else r) else bif v then b::r else r)
theorem p2 (r:LN) (a b z:Nat) (u v:B):(p1 r a b z u v).map m4=o9 r a b z u v:=by cases u<;>cases v<;>rfl
def p5:L t->Nat->Option t | [],_=>none | x::_,0=>some x | _::xs,n+1=>p5 xs n
theorem p6:∀ {l:L t} {n:Nat} {x:t},p5 l n=some x->x ∈ l | [],_,_,h=>by cases h | _::_,0,_,h=>by cases h;exact .head _ | _::_,_+1,_,h=>.tail _ (p6 h)
def p7:LN->B | []=>true | [x]=>Nat.blt x (2^64) | x::y::l=>Nat.blt x y&&p7 (y::l)
theorem p8 {l:LN} (h:p7 l=true):l.Pairwise (·<·)/\∀ x ∈ l,x<2^64:=by
 induction l with
 | nil=>exact ⟨.nil,fun _ h=>by cases h⟩
 | cons x l ih=>cases l with
  | nil=>simp only [p7,bl] at h;exact ⟨pairwise_cons.mpr ⟨fun _ m=>(by cases m),.nil⟩,fun v hv=>ms.mp hv▸h⟩
  | cons y l=>
   simp only [p7,ba,bl] at h;obtain ⟨i1,i2⟩:=ih h.2;have hy:=pairwise_cons.mp i1
   exact ⟨pairwise_cons.mpr ⟨fun v hv=>(mc.mp hv).elim (·▸h.1) (Nat.lt_trans h.1 <| hy.1 v ·),i1⟩,fun v hv=>(mc.mp hv).elim (·▸Nat.lt_trans h.1 (i2 y (.head _))) (i2 v)⟩
def LevelN (u:B) (T k:Nat) (Ws:L LN):Prop:=u=true->∀ s ∈ Ws,k9 (m4 T) k (s.map m4)
theorem LevelN_nil (u T k):LevelN u T k []:=fun _ _ h=>by cases h
theorem LevelN_append {u T k D1 D2} (h1:LevelN u T k D1) (h2:LevelN u T k D2):LevelN u T k (D1++D2):=fun hu s hs=>(ma.mp hs).elim (h1 hu s) (h2 hu s)
theorem lowSearch {u R T E K W'} (hB:baseOK T R E=true) (hI:LevelN u T K W') (h:W'.contains (R.map m9)=true):LowN u R T (K+1):=fun hu=>by
 have b:=o3 hB;apply m2 b.2.2.2.2.2 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2.1
 simp only [cm,decide_eq_true_eq] at h;simpa only [o1,map_map,Function.comp_def] using hI hu (R.map m9) h
def q3 {R S:Type} (f:S->R) (a:f5 R):f5 S:=(a <| f ·)
theorem q5 {R S:Type} (f:S->R) {g s ws} (h:g5 g s ws) (nc:¬f9 (q3 f g)) {rt:L (f5 S)} {p bk L} (hp:g4 rt p bk) (hs:∀ a ∈ ws.map (q3 f),g2 bk a) (hl:∀ q bs,g4 rt q bs->g2 bs (q3 f g)->L<=q):
  L+g1 (ws.map (q3 f))<=p+s:=by
 have qr:∀ {s ws},g5 g s ws->g5 (q3 f g) s (ws.map (q3 f)):=by
  intro s;induction s with
  | zero=>intro _ h;exact h.map (q3 f)
  | succ _ ih=>
   intro _ ⟨o,u,v,a,b,r,hd,pm,tl⟩
   have h1:=ih tl;rw [mp,j5,j5,show q3 f (f8 o a b)=f8 o (q3 f a) (q3 f b) by unfold q3 f8;split;rfl;split;rfl;split<;>rfl] at h1
   exact ⟨o,u,v,q3 f a,q3 f b,r.map (q3 f),hd,pm.map (q3 f),h1⟩
 obtain ⟨q,bs,hq,ht,hle⟩:=h7 nc (qr h) rt hp hs;have:=hl q bs hq ht;omega
abbrev SliceD:=Nat×Nat×LN×B
def SliceProp (u:B) (R:LN) (T:Nat) (s:SliceD):Prop:=
 u=true->(∃ (f:a4->a4) (rt:L a3),(∀ r,c1 (f r) (m4 s.1)=true)/\(∀ a ∈ o1 R,g2 (rt.map h8) (q3 f (h8 a)))/\¬f9 (q3 f (h8 (m4 T)))/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->s.2.1<=p)/\∀ v ∈ s.2.2.1,v ∈ R
def q6:LN->B | []=>true | x::xs=> !(xs.contains x)&&q6 xs
def q8:LN->Nat->Nat->Nat | [],w,_=>w | v::vs,w,r=>q8 vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r/2)
theorem q9 (v i:Nat) (b:B):(if b=true then Nat.pow 2 v else 0:Nat).testBit i=(b&&decide (i=v)):=by
 cases b;exact bz _;simp only [↓reduceIte,bta,show Nat.pow 2 v=2^v from rfl,Nat.testBit_two_pow];by_cases h:i=v;subst h;simp only [dt];simp only [h,Ne.symm h,df]
theorem r1 (vs:LN) (w r i:Nat) (hi:i ∉ vs):(q8 vs w r).testBit i=w.testBit i:=by
 induction vs generalizing w r with | nil=>rfl | cons v vs ih=>rw [q8,ih _ _ (hi <| .tail _ ·),n3,q9,decide_eq_false (fun h:i=v=>hi (h▸.head _)),baf,bof]
def r3 (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w:Nat) (fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8 vs w r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSlice {u R T E R' E' G d L vs w fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3 u R T R' G d vs w fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨_,w6⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r2:∀ (vs:LN) w r j (_ :j<vs.length),vs.Nodup->(∀ v ∈ vs,w.testBit v=false)->(q8 vs w r).testBit vs[j]=r.testBit j:=fun vs=>by
  induction vs with
  | nil=>intro _ _ _ hj;cases hj
  | cons v vs ih=>
   intro w r j hj nd hw;obtain ⟨vn,nd'⟩:=nc.mp nd;cases j with
   | zero=>
    have hm:Nat.beq (Nat.mod r 2) 1=r.testBit 0:=by change (r%2==1)=r.testBit 0;rw [Nat.testBit_zero];rcases m2o r with h | h<;>rw [h]<;>rfl
    simp only [q8,getElem_cons_zero];rw [r1 vs _ _ v vn,n3,q9,hw v (.head _),hm,decide_eq_true rfl,bat,bfo]
   | succ j=>
    simp only [q8,getElem_cons_succ];rw [ih _ (r/2) j (Nat.lt_of_succ_lt_succ hj) nd' fun x hx=>by rw [n3,q9,hw x (.tail _ hx),decide_eq_false fun h:x=v=>vn (h▸hx),baf,bof]]
    rw [<-Nat.pow_one 2,<-Nat.shiftRight_eq_div_pow,Nat.testBit_shiftRight,Nat.add_comm 1 j]
 let f:a4->a4:=fun r=>⟨q8 vs w r.val,r0 vs w r.val w6 fun v hv=>R6 v (hvs v hv).1⟩
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases iv:i ∈ vs
  · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
    rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
    exact .inl (m3m (m3m jR))
  · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r)];exact r1 vs w r.val i iv⟩)
 have obs:q3 f (h8 (m4 T))=if fl then f6 (h8 (m4 G)) else h8 (m4 G):=funext fun r=>by
  have q:=(hr r.val r.isLt).2;change c1 (f r) (m4 T)=_;rw [n1];cases fl<;>simp only [Bool.xor_false,Bool.xor_true,bf,it_,if_] at q ⊢;exact q.trans (n1 r G).symm;change _ = !(c1 r (m4 G));rw [n1,<-q,Bool.not_not]
 refine ⟨⟨f,o1 R',fun r=>(n1 (f r) d).trans (hr r.val r.isLt).1,hav,?_,?_⟩,fun v hv=>(hvs v hv).1⟩
 · rw [obs];cases fl;exact m3 b'.2.2.2.2.2;exact fun ⟨v,hv⟩=>m3 b'.2.2.2.2.2 ⟨!v,g9 (h8 (m4 G))▸congrArg f6 hv⟩
 · rw [obs];cases fl;exact hL hu;exact fun p bk hrp ha=>hL hu p bk hrp (g9 (h8 (m4 G))▸h1 ha)
def u3 (d v:Nat):B:=let m:=Nat.land v d;Nat.beq m 0||Nat.beq m d
def r5 (d v:Nat):Nat:=bif u3 d v then 1 else 0
def r6 (d:Nat):LN->Nat | []=>0 | v::l=>Nat.add (r5 d v) (r6 d l)
def r7 (u:B) (P:LN):L N3->LN | []=>P | c::cs=>r7 u (bif (u||Nat.blt c.1 2) then P++[n0 c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def r8 (d:Nat) (vs:LN):LN:=vs.map fun v=>Nat.land (m9 v) d
abbrev r9 (f:a4->a4) (v:Nat):f5 a4:=q3 f (h8 (m4 v))
def t0 (f:a4->a4) (bk:L (f5 a4)) (P:LN):Prop:=∀ v ∈ P,g2 bk (r9 f v)
theorem t1 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r9 f (Nat.land v d)=r9 f v:=funext fun r=>by have h:=dm r;rw [n1] at h;unfold r9 q3 h8;rw [n1,n1,n2,h,bat]
theorem t5 {f:a4->a4} {d:Nat} (dm:∀ r,c1 (f r) (m4 d)=true) (v:Nat):r5 d v<=g0 (r9 f v):=by
 unfold r5;cases h:u3 d v;exact Nat.zero_le _
 have c:f9 (r9 f v):=by rw [<-t1 dm v];unfold u3 at h;rw [bo] at h;rcases h with h | h;exact ⟨false,funext fun r=>by rw [be h];exact (n1 (f r) 0).trans (bz _)⟩;exact ⟨true,funext fun r=>by rw [be h];exact dm r⟩
 simp only [g0,c,↓reduceIte];exact Nat.le_refl 1
theorem t7 {f:a4->a4} {rt bk p P} (o a b:Nat) (hr:g4 rt p bk) (hP:t0 f bk P) (ha:g2 bk (r9 f a)) (hb:g2 bk (r9 f b)):
  ∃ nxt,g4 rt (p+1) nxt/\t0 f nxt P/\g2 nxt (r9 f (n0 o a b))/\∀ v,g2 bk v->g2 nxt v:=by
 obtain ⟨e,he,eq⟩:∃ e,e<4/\∀ x y,a8 o x y=a8 e x y:=if h:o<4 then ⟨o,h,fun _ _=>rfl⟩ else ⟨3,by decide,fun x y=>by simp only [a8,show o≠0 by omega,show o≠1 by omega,show o≠2 by omega,Nat.reduceEqDiff,if_]⟩
 have hn:r9 f (n0 o a b)=f8 e (r9 f a) (r9 f b):=by unfold r9;rw [n7,eq,j4];unfold q3 f8;split;rfl;split;rfl;split<;>rfl
 obtain ⟨op,x,y,e1,hx,hy,_,_⟩:=h5 he ha hb
 exact ⟨_,⟨op,bk,x,y,hr,hx,hy,rfl⟩,fun v hv=>h3 _ (hP v hv),by rw [hn,e1];exact .inl (.head _),fun _=>h3 _⟩
abbrev u0:=Nat×Nat×Nat×LN
def u1 (d:Nat) (P:LN) (m:Nat):B:=let dm:=Nat.xor d m;P.any fun x=>Nat.beq x m||Nat.beq x dm
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B) (c:u0):B:=
 match u2 c.1 c.2.2.2 r 0 with
 | none=>false
 | some s0=>
  let ma:=Nat.land a c.1;let ca:=Nat.beq ma 0||Nat.beq ma c.1
  if u&& !(ca||u1 c.1 c.2.2.2 ma) then false else
  let mb:=Nat.land b c.1;let cb:=Nat.beq mb 0||Nat.beq mb c.1
  if v&& !(cb||u1 c.1 c.2.2.2 mb) then false else
  let mz:=Nat.land z c.1;let cz:=Nat.beq mz 0||Nat.beq mz c.1
  let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
  if cz||u1 c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s)
  else (ca||u1 c.1 c.2.2.2 ma)&&(cb||u1 c.1 c.2.2.2 mb)&&Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,u1,bo,an] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | ⟨x,hx,h | h⟩
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · exact be h▸hP' x hx
  · have e:=hP' x hx;rw [be h,show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
 have u5:∀ (l:LN) acc s0,u2 d P l acc=some s0->(∀ w ∈ l,g2 bk (r9 f w))/\acc+r6 d l=s0:=fun l=>by
  induction l with
  | nil=>intro _ _ h;simp only [u2,Option.some.injEq] at h;exact ⟨fun _ hv=>(by cases hv),by dsimp only [r6];omega⟩
  | cons w ws ih=>
   intro acc s0 h;unfold u2 at h;dsimp only at h
   cases hc:u3 d w
   · have c':=hc;unfold u3 at c';simp only [c',bf,↓reduceIte] at h
     cases ha:u1 d P (Nat.land w d);simp only [ha,bf,↓reduceIte] at h;cases h
     simp only [ha,↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih acc s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [ha,Bool.or_true])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simpa only [bcf,Nat.add_eq,Nat.zero_add] using i2⟩
   · have c':=hc;unfold u3 at c';simp only [c',↓reduceIte] at h;obtain ⟨i1,i2⟩:=ih (Nat.add acc 1) s0 h
     exact ⟨fun x hx=>(mc.mp hx).elim (·▸av hP (by rw [hc,Bool.true_or])) (i1 x),by change acc+Nat.add (bif u3 d w then 1 else 0) (r6 d ws)=s0;rw [hc];simp only [bct,Nat.add_eq] at i2 ⊢;omega⟩
 have hk:∀ (p c' u':B) {m:B},(if p&& !(c'||u') then false else m)=true->(p=true->(c'||u')=true)/\m=true:=fun p c' u' {m} h=>by
  cases p;exact ⟨fun h=>(by cases h),h⟩;cases hu:c'||u';simp only [hu,bnf,bta,↓reduceIte] at h;cases h;simp only [hu,bnt,baf,bf,↓reduceIte] at h;exact ⟨fun _=>rfl,h⟩
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  obtain ⟨hka,h⟩:=hk u _ _ h;obtain ⟨hkb,h⟩:=hk v _ _ h
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,ba,bl] at h
     obtain ⟨⟨a',b'⟩,lt⟩:=h;obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP a') (av hP b')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at lt;unfold u3 at hs;rwa [hs] at lt⟩
   · have z':=hz;unfold u3 at z';simp only [z',↓reduceIte,bl] at h
     exact ⟨_,bk,hr,hP,av hP hz,fun _ h=>h,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
  obtain ⟨q,b',r1,r2,r3,adv,r4⟩:=key;intro k' hkl run
  have km:((o9 r a b (n0 o a b) u v).map h8).map (q3 f)=r9 f (n0 o a b)::b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f))):=by simp only [o9,mp,j5,map_map,Function.comp_def,r9]
  have sp:∀ w ∈ ((o9 r a b (n0 o a b) u v).map h8).map (q3 f),g2 b' w:=by
   rw [km];intro w hw;rcases mc.mp hw with rfl | hw;exact r3
   have m2:∀ {c:B} {x:f5 a4} {l},w ∈ b2 c x l->(c=true/\w=x)\/w ∈ l:=fun {c}=>by cases c;exact .inr;exact fun h=>(mc.mp h).imp (⟨rfl,·⟩) id
   rcases m2 hw with ⟨hu,rfl⟩ | hw;exact av r2 (hka hu)
   rcases m2 hw with ⟨hv,rfl⟩ | hw;exact av r2 (hkb hv)
   obtain ⟨x,hx,rfl⟩:=mm.mp hw;exact adv _ (h1 x hx)
  have bd:=q5 f (j7 run) nc r1 sp lo;rw [km] at bd
  change cL+(g0 (r9 f (n0 o a b))+g1 (b2 u (r9 f a) (b2 v (r9 f b) (r.map (r9 f)))))<=q+k' at bd
  have mk:∀ kp a (l:L (f5 a4)),(bif kp then r5 d a else 0)+g1 l<=g1 (b2 kp (r9 f a) l):=fun kp a l=>by cases kp;simp only [b2,bcf,bf,if_,Nat.zero_add,Nat.le_refl];exact Nat.add_le_add_right (t5 dm a) _
  have m3:∀ l:LN,r6 d l<=g1 (l.map (r9 f)):=fun l=>by induction l with | nil=>exact Nat.le_refl 0 | cons w _ ih=>rw [mp];exact Nat.add_le_add (t5 dm w) ih
  have:=mk u a (b2 v (r9 f b) (r.map (r9 f)));have:=mk v b (r.map (r9 f));have:=m3 r;have:=t5 dm (n0 o a b);omega
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,r7 u (r8 s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z:L SliceD} {C:L (Nat×L N3)} (hZ:∀ s ∈ Z,SliceProp u R T s) (hC:C.all (Nat.blt ·.1 Z.length)=true):u=true->∀ c ∈ C.map (mkCut u Z),u9 R T c:=fun hu c hc=>by
 subst hu;obtain ⟨q,hq,rfl⟩:=mm.mp hc
 have hi:q.1<Z.length:=by simpa only [bl] using ae.mp hC q hq
 have hm:Z.getD q.1 (0,0,[],false) ∈ Z:=by rw [gd,getElem?_eq_getElem hi];exact getElem_mem hi
 obtain ⟨⟨f,rt,dm,bs,nc,lo⟩,hv⟩:=hZ _ hm rfl
 have t9:∀ (cs:L N3) {bk p P},g4 (rt.map h8) p bk->t0 f bk P->∃ n,g4 (rt.map h8) (p+cs.length) n/\t0 f n (r7 true P cs):=fun cs=>by
  induction cs with
  | nil=>exact fun hr hP=>⟨_,hr,hP⟩
  | cons c cs ih=>
   intro bk p P hr hP
   have gd0:∀ i,g2 bk (r9 f (P.getD i 0)):=fun i=>by rw [gd];cases h:P[i]? with | none=>exact .inr (.inl ⟨false,funext fun r=>(n1 (f r) 0).trans (bz _)⟩) | some a=>exact hP a (mem_of_getElem? h)
   obtain ⟨n,h1,h2,h3,_⟩:=t7 c.1 _ _ hr hP (gd0 c.2.1) (gd0 c.2.2)
   obtain ⟨o,o1,o2⟩:=ih h1 fun v hv=>(ma.mp hv).elim (h2 v) (ms.mp ·▸h3)
   exact ⟨o,by rw [lc,show p+(cs.length+1)=p+1+cs.length by omega];exact o1,o2⟩
 have g0':g4 (rt.map h8) 0 (rt.map h8):=rfl
 obtain ⟨bk,b1,b2⟩:=t9 q.2 g0' fun v hv'=>by obtain ⟨j,hj,rfl⟩:=mm.mp hv';rw [t1 dm];exact bs _ (m3m (hv j hj))
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2,lo⟩
def v1 (f:a4->a4) (a:a3):=h9 fun r=>c1 (f r) a
theorem v3 (f:a4->a4) (o:∀ y,∃ x,f x=y) {a b:a3} (h:v1 f a=v1 f b):a=b:=c6 fun r=>by obtain ⟨x,hx⟩:=o r;have e:=congrArg (c1 x) h;simp only [v1,j0,hx] at e;exact e
theorem v4 {T k S} (h:b3 T k S) (f:a4->a4) (o:∀ y,∃ x,f x=y):b3 (v1 f T) k (S.map (v1 f)):=by
 have vb:∀ d a b,v1 f (a8 d a b)=a8 d (v1 f a) (v1 f b):=fun d a b=>c6 fun r=>by simp only [v1,j0,c5]
 have pp:∀ v,a9 v->a9 (v1 f v):=fun v p=>⟨fun e=>p.1 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c2]).symm)),fun e=>p.2 (v3 f o (e.trans (c6 fun r=>by simp only [v1,j0,c3]).symm))⟩
 induction k generalizing S with
 | zero=>exact ⟨h.1.map (v1 f),pp _ h.2⟩
 | succ _ ih=>
  obtain ⟨a,b,r,d,u,v,hd,hp,ha,hb,e,hf,r1,r2,nr,tl⟩:=h;have h1:=ih tl;rw [mp,j5,j5,vb] at h1
  have ni:∀ x (l:L a3),x ∉ l->v1 f x ∉ l.map (v1 f):=fun x l hx m=>by obtain ⟨y,hy,q⟩:=mm.mp m;exact hx (v3 f o q▸hy)
  exact ⟨v1 f a,v1 f b,r.map (v1 f),d,u,v,hd,hp.map (v1 f),pp _ ha,pp _ hb,fun q=>e (v3 f o q),vb d a b▸ni _ _ hf,ni _ _ r1,ni _ _ r2,a2 nr fun _ _ _ _=>v3 f o,h1⟩
def v5:Nat->Nat | 0=>2459565876494606882 | 1=>868082074056920076 | 2=>67555025218437360 | 3=>280375465148160 | _=>4294901760
def v6:Nat->Nat | 0=>4919131752989213764 | 1=>3472328296227680304 | 2=>1080880403494997760 | 3=>71776119077928960 | _=>281470681743360
def v7:Nat->Nat | 0=>11068046444225730969 | 1=>14106333703424951235 | 2=>17298308644996116495 | 3=>18374687579166474495 | _=>18446462598732906495
def v8:Nat->Nat | 0=>1 | 1=>2 | 2=>4 | 3=>8 | _=>16
def v9 (i v:Nat):Nat:=Nat.lor (Nat.lor (Nat.land v (v7 i)) (Nat.land v (v5 i)<<<v8 i)) (Nat.land v (v6 i)>>>v8 i)
def x0 (i:Nat) (r:a4):a4:=if (v5 i).testBit r.val then Fin.ofNat 64 (r.val+v8 i) else if (v6 i).testBit r.val then Fin.ofNat 64 (r.val - v8 i) else r
def x1 (i:Nat) (r:a4):Prop:=
 ((v7 i).testBit r.val=true/\(x0 i r).val=r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\v8 i<=r.val/\(x0 i r).val=r.val - v8 i/\(v5 i).testBit (r.val - v8 i)=true/\(v6 i).testBit (v8 i+r.val)=false)\/
 ((v7 i).testBit r.val=false/\(x0 i r).val=v8 i+r.val/\(decide (v8 i<=r.val)&&(v5 i).testBit (r.val - v8 i))=false/\(v6 i).testBit (v8 i+r.val)=true)
theorem x2:∀ (i:Fin 5) (r:a4),x1 i.val r/\x0 i.val (x0 i.val r)=r:=by unfold x1;decide+kernel
theorem x3 (i:Nat) (hi:i<5) (v:Nat):m4 (v9 i v)=v1 (x0 i) (m4 v):=c6 fun r=>by
 simp only [v1,j0,n1,v9,n3,Nat.testBit_shiftRight,n2,show (Nat.land v (v5 i)<<<v8 i).testBit r.val=(decide (v8 i<=r.val)&&(v.testBit (r.val - v8 i)&&(v5 i).testBit (r.val - v8 i))) by rw [<-n2];simpa only [ge_iff_le] using Nat.testBit_shiftLeft (Nat.land v (v5 i))]
 rcases (x2 ⟨i,hi⟩ r).1 with ⟨h1,h2,h3,h4⟩ | ⟨h1,h2,h3,h4,h5⟩ | ⟨h1,h2,h3,h4⟩
 · change (x0 i r).val=r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [bat,baf,bof];rw [h3];simp only [baf,bof,bat]
 · change (x0 i r).val=r.val - v8 i at h3;rw [h3,h1,h4,h5,decide_eq_true h2];simp only [baf,bat,bta,bfo,bof]
 · change (x0 i r).val=v8 i+r.val at h2;rw [h2,h1,h4];cases hd:decide (v8 i<=r.val)<;>simp only [hd,bfa,bta] at h3 ⊢;simp only [baf,bfo,bat];rw [h3];simp only [baf,bfo,bat]
def x4 (l:LN) (v:Nat):Nat:=l.foldl (fun v i=>v9 i v) v
theorem x5:∀ (l:LN) (_ :∀ i ∈ l,i<5) {a b:Nat},m4 (x4 l a)=m4 (x4 l b)->m4 a=m4 b
 | [],_,_,_,h=>h
 | i::l,hl,a,b,h=>by have hi:=hl i (.head _);have e:=x5 l (fun j hj=>hl j (.tail _ hj)) h;rw [x3 i hi a,x3 i hi b] at e;exact v3 (x0 i) (fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩) e
def x6 (T:Nat) (l:LN):B:=l.all (Nat.blt · 5)&&Nat.beq (x4 l T) T
theorem x7 {T k} (l:LN) (hT:x6 T l=true) (s:LN) (h:k9 (m4 T) k ((s.map (x4 l)).map m4)):k9 (m4 T) k (s.map m4):=by
 simp only [x6,ba,ae,bl] at hT
 have hp:∀ (l:LN),(∀ i ∈ l,i<5)->∀ T (s:LN),k9 (m4 (x4 l T)) k ((s.map (x4 l)).map m4)->k9 (m4 T) k (s.map m4):=fun l=>by
  induction l with
  | nil=>exact fun _ _ s hs=>by rwa [show s.map (x4 [])=s from map_id s] at hs
  | cons i l ih=>
   intro hl T s hs;have hi:=hl i (.head _)
   have s':=ih (fun j hj=>hl j (.tail _ hj)) (v9 i T) (s.map (v9 i)) (by rwa [show (s.map (v9 i)).map (x4 l)=s.map (x4 (i::l)) by rw [map_map];rfl])
   intro k' hk run;have r2:=v4 run (x0 i) fun r=>⟨x0 i r,(x2 ⟨i,hi⟩ r).2⟩
   rw [<-x3 i hi T,<-show (s.map (v9 i)).map m4=(s.map m4).map (v1 (x0 i)) by simp only [map_map,Function.comp_def,x3 i hi]] at r2;exact s' k' hk r2
 exact hp l hT.1 T s (by rw [be hT.2];exact h)
abbrev y3:=Nat×Nat×Nat×Nat×Nat×Nat
abbrev y4:=Nat×Nat×Nat×Nat×Nat×Nat×Nat×Nat×B
def mkKwM (_ :y3):y4:=(0,0,0,0,0,0,0,0,false)
def ofL:LN->Nat | []=>0 | x::xs=>Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem z1 {v i:Nat} (h:v<2^i):v.testBit i=false:=by rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt h];rfl
theorem z3:∀ i a b,(Nat.sub a (Nat.land a b)).testBit i=(a.testBit i&& !(b.testBit i)):=fun i=>by
 have hm:∀ a b,(a&&&b)%2=a%2*(b%2):=fun a b=>by have t:=Nat.testBit_and a b 0;simp only [Nat.testBit_zero] at t;rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rcases m2o (a&&&b) with h3 | h3<;>rw [h1,h2,h3] at t ⊢<;>first | rfl | cases t
 induction i with
 | zero=>intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b;change (a - (a&&&b)).testBit 0=_;simp only [Nat.testBit_zero];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m ⊢<;>have:(a - (a&&&b))%2=a%2 - (a&&&b)%2:=(by omega)<;>rw [this,h1,m]<;>decide
 | succ i ih=>
  intro a b;have hl:a&&&b<=a:=Nat.and_le_left;have m:=hm a b
  have hd:(a&&&b)/2=a/2&&&b/2:=by simpa only [Nat.pow_one] using @Nat.and_div_two_pow a b 1
  have hs:(a - (a&&&b))/2=a/2 - (a/2&&&b/2):=by rw [<-hd];rcases m2o a with h1 | h1<;>rcases m2o b with h2 | h2<;>rw [h1,h2] at m<;>omega
  change (a - (a&&&b)).testBit (i+1)=_;rw [Nat.testBit_succ,Nat.testBit_succ,Nat.testBit_succ,hs];exact ih (a/2) (b/2)
def z7 (N:Nat):Nat->Nat | 0=>0 | m+1=>Nat.add 1 (Nat.mul (z7 N m) (Nat.pow 2 N))
theorem z8 (N:Nat):∀ m x,x<2^N->Nat.mul x (z7 N m)<2^(m*N)
 | 0,_,_=>by simp only [z7,Nat.zero_mul,Nat.pow_zero];exact Nat.zero_lt_one
 | m+1,x,hx=>by
  have ih:=z8 N m x hx;change x*z7 N m<_ at ih;change x*(1+z7 N m*2^N)<2^((m+1)*N)
  rw [Nat.mul_add,Nat.mul_one,<-Nat.mul_assoc,Nat.succ_mul,Nat.pow_add]
  exact Nat.lt_of_lt_of_le (by rw [Nat.succ_mul,Nat.add_comm];exact Nat.add_lt_add_left hx _) (Nat.mul_le_mul_right _ ih)
theorem z9 (N:Nat):∀ m x,x<2^N->∀ i j,i<m->j<N->(Nat.mul x (z7 N m)).testBit (i*N+j)=x.testBit j
 | 0,_,_,_,_,hi,_=>by omega
 | m+1,x,hx,i,j,hi,hj=>by
  rw [show Nat.mul x (z7 N (m+1))=2^N*Nat.mul x (z7 N m)+x by change x*(1+z7 N m*2^N)=_;rw [Nat.mul_add,Nat.mul_one,Nat.add_comm x,<-Nat.mul_assoc,Nat.mul_comm _ (2^N)];rfl,Nat.testBit_two_pow_mul_add _ hx]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,hj,it_]
  | succ i'=>have h0:¬(Nat.succ i'*N+j<N):=(by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega);simp only [h0,↓reduceIte];rw [Nat.succ_mul,show i'*N+N+j - N=i'*N+j by omega];exact z9 N m x hx i' j (by omega) hj
def aa0 (bm pn w:Nat):LN->Nat | []=>0 | m::ms=>Nat.lor (bif m8 w m then bm else 0) (Nat.mul (aa0 bm pn w ms) pn)
theorem aa1 (N w:Nat):∀ P:LN,aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))<2^(P.length*N)
 | []=>by simp only [map_nil,aa0,length_nil,Nat.zero_mul,Nat.pow_zero];decide
 | p::ps=>by
  simp only [mp,aa0,lc,Nat.succ_mul,n6]
  refine Nat.or_lt_two_pow (Nat.lt_of_lt_of_le (by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos) (pl (Nat.le_add_left N _))) ?_
  change aa0 _ _ _ _*2^N<2^(ps.length*N+N);rw [Nat.pow_add];exact Nat.mul_lt_mul_of_pos_right (aa1 N w ps) (Nat.two_pow_pos N)
theorem aa2 (N w:Nat):∀ (P:LN) i j (_ :i<P.length) (_ :j<N),(aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i*N+j)=w.testBit P[i]
 | [],_,_,hi,_=>by cases hi
 | p::ps,i,j,hi,hj=>by
  simp only [mp,aa0,n3,n6];let A:=aa0 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))
  have hb:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0)<2^N:=by cases w.testBit p;exact Nat.two_pow_pos N;exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
  have hs:∀ k,(Nat.mul A (Nat.pow 2 N)).testBit k=(decide (k>=N)&&A.testBit (k - N)):=fun k=>by change (A*2^N).testBit k=_;rw [<-Nat.shiftLeft_eq,Nat.testBit_shiftLeft]
  cases i with
  | zero=>simp only [Nat.zero_mul,Nat.zero_add,getElem_cons_zero];rw [hs,decide_eq_false (by omega),bfa,bof];cases w.testBit p;exact bz _;change (2^N - 1).testBit j=true;rw [Nat.testBit_two_pow_sub_one,decide_eq_true hj]
  | succ i'=>
   have h1:(bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i'*N+j)=false:=z1 (Nat.lt_of_lt_of_le hb (pl (by have:=Nat.le_mul_of_pos_left N (Nat.succ_pos i');omega)))
   simp only [getElem_cons_succ];rw [h1,bfo,hs,Nat.succ_mul,decide_eq_true (by omega),bta,show i'*N+N+j - N=i'*N+j by omega]
   exact aa2 N w ps i' j (Nat.lt_of_succ_lt_succ hi) hj
theorem aa6 {T k:Nat} {P Q l:LN} {m:Nat} (hP:P.all (fun p=>Nat.blt p 64&&T.testBit p)=true) (hQ:Q.all (fun q=>Nat.blt q 64&& !(T.testBit q))=true) (hlt:m<2^(P.length*Q.length)) (hne:Nat.beq m (2^(P.length*Q.length) - 1)=false) (hcov:∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]):k9 (m4 T) k (l.map m4):=by
 have hex:∃ idx<P.length*Q.length,m.testBit idx=false:=Classical.byContradiction fun h=>by
  have heq:m=2^(P.length*Q.length) - 1:=eqb fun idx=>by
   rw [Nat.testBit_two_pow_sub_one];by_cases hi:idx<P.length*Q.length
   · simp only [hi,dt];cases hb:m.testBit idx;exact False.elim (h ⟨idx,hi,hb⟩);rfl
   · simp only [hi,df];exact z1 (Nat.lt_of_lt_of_le hlt (pl (by omega)))
  rw [heq,Nat.beq_refl] at hne;cases hne
 obtain ⟨d,hd,tb⟩:=hex
 have qp:0<Q.length:=Classical.byContradiction fun h=>by have:Q.length=0:=(by omega);rw [this,Nat.mul_zero] at hd;omega
 have hi:d/Q.length<P.length:=Nat.div_lt_of_lt_mul (Nat.mul_comm P.length Q.length▸hd)
 have hj:d%Q.length<Q.length:=Nat.mod_lt d qp
 have pi:=ae.mp hP P[d/Q.length] (getElem_mem hi);have qj:=ae.mp hQ Q[d%Q.length] (getElem_mem hj);simp only [ba,bl,bn] at pi qj
 intro _ _ run;obtain ⟨v,hv,ne⟩:=k5 run (r:=⟨P[d/Q.length],pi.1⟩) (s:=⟨Q[d%Q.length],qj.1⟩) (by rw [n1,n1,pi.2,qj.2];decide)
 obtain ⟨x,hx,rfl⟩:=mm.mp hv;apply ne;rw [n1,n1];exact hcov _ _ hi hj x hx ((Nat.mul_comm _ _▸Nat.div_add_mod d Q.length).symm▸tb)
def aa7:Nat->L t->L t->L (L t) | _,a,[]=>bif a.isEmpty then [] else [a.reverse] | 0,a,x::xs=>a.reverse::aa7 15 [x] xs | n+1,a,x::xs=>aa7 n (x::a) xs
def toC16 (l:L t):L (L t):=aa7 16 [] l
def aa8 (cs:L (L t)) (i:Nat):Option t:=match p5 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa9 {l:L t} {i:Nat} {x:t} (h:aa8 (toC16 l) i=some x):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 unfold aa8 at h;cases hb:p5 (toC16 l) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;rcases gm (p6 hb) (p6 h) with hm | hm;cases hm;exact hm
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L LN)
def ab0 (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,k,n0,n1,nl,cs,ps,nx):=c
 bif Nat.blt i n0 then (match aa8 cs i with | some ct=>k7b_2 k r a b z u v ct | none=>false)
 else bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa8 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else match hs with | h::hs'=>if ab0 c (p++q) a b z u v h then some hs' else none | []=>none
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (p q hs:LN):Option LN:=
 let m:=Nat.lor kR kz
 ab2 c rl p q a b z false false m (ab2 c rl p q a b z false true (Nat.lor m kb) (ab2 c rl p q a b z true false (Nat.lor m ka) (ab2 c rl p q a b z true true (Nat.lor m (Nat.lor ka kb)) (some hs))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (p q:LN):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some hs else ab3 c rl a b z ka kb kR kz p q hs
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q hs:LN):Option LN:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) p q (some hs)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) p q h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) p q h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) p q h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | y::bs,_::q,_::sfs,pk,hs=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q hs with | none=>none | some hs'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->LN->Option LN
 | [],_,_,_,hs=>some hs
 | x::as,_::q,_::sfs,pk,hs=>
  match ab5 c rl s x p as q sfs pk hs with | none=>none | some hs'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) hs'
 | _,_,_,_,hs=>some hs
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 hs
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0 c T bm pn rm P Q ss hs'
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L LN)) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC16 nx)
def ac2 (P Q:LN) (x:N4):Prop:=x.2.1<2^(P.length*Q.length)/\x.2.2.1<2^(P.length*Q.length)/\x.2.2.2<2^(P.length*Q.length)/\x.1<2^64/\∀ i j (_ :i<P.length) (_ :j<Q.length),x.2.1.testBit (i*Q.length+j)=x.1.testBit P[i]/\x.2.2.1.testBit (i*Q.length+j)=x.1.testBit Q[j]/\x.2.2.2.testBit (i*Q.length+j)=(x.1.testBit P[i]!=x.1.testBit Q[j])
def ac3 (P Q:LN) (m:Nat) (l:LN):Prop:=m<2^(P.length*Q.length)/\∀ i j (_ :i<P.length) (_ :j<Q.length),∀ w ∈ l,m.testBit (i*Q.length+j)=false->w.testBit P[i]=w.testBit Q[j]
theorem ac4 {P Q m1 m2 l1 l2} (h1:ac3 P Q m1 l1) (h2:ac3 P Q m2 l2):ac3 P Q (Nat.lor m1 m2) (l1++l2):=
 ⟨Nat.or_lt_two_pow h1.1 h2.1,fun i j hi hj w hw hm=>by rw [n3,Bool.or_eq_false_iff] at hm;exact (ma.mp hw).elim (h1.2 i j hi hj w · hm.1) (h2.2 i j hi hj w · hm.2)⟩
theorem ac5 {P Q x} (hx:ac2 P Q x):ac3 P Q x.2.2.2 [x.1]:=
 ⟨hx.2.2.1,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;have hb:=(hx.2.2.2.2 i j hi hj).2.2;rw [hm] at hb;revert hb;cases x.1.testBit P[i]<;>cases x.1.testBit Q[j]<;>decide⟩
theorem ac6 {P Q pk p} {x:N4} (hx:ac2 P Q x) (hk:ac3 P Q pk p):ac3 P Q (Nat.lor pk x.2.2.2) (x.1::p):=by
 have c:=ac4 (ac5 hx) hk;rwa [show Nat.lor x.2.2.2 pk=Nat.lor pk x.2.2.2 from Nat.or_comm ..] at c
theorem ac7 (P Q:LN):∀ (ws:L N4),(∀ x ∈ ws,ac2 P Q x)->ac3 P Q ((ab1 ws).headD 0) (ws.map Prod.fst)
 | [],_=>⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩
 | x::xs,hxs=>by
  have ih:=ac7 P Q xs fun y hy=>hxs y (.tail _ hy);have hx:=ac5 (hxs x (.head _))
  unfold ab1;cases hs:ab1 xs with
  | nil=>rw [hs,headD_nil] at ih;have lz:Nat.lor x.2.2.2 0=x.2.2.2:=eqb fun i=>(by rw [n3,bz,bof]);rw [headD_cons,mp,<-lz,<-singleton_append];exact ac4 hx ih
  | cons=>rw [hs,headD_cons] at ih;simpa only [headD_cons,mp,singleton_append] using ac4 hx ih
theorem ab2x {c rl p q a b z u v m o r} (h:ab2 c rl p q a b z u v m o=some r):∃ hs,o=some hs/\ab2 c rl p q a b z u v m (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz p q o r} (h:k7b_1 c rl s a b z ka kb kR kz p q o=some r):∃ hs,o=some hs/\k7b_1 c rl s a b z ka kb kR kz p q (some hs)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0 {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0 (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0 q1 at h;dsimp only at h
 cases e1:Nat.blt hi t.cuts.length
 · rw [e1,bcf] at h;cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
   · rw [e2,bcf] at h
     cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1] at h;cases h
     | some l=>cases hn1:aa8 (toC16 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
       | none=>rw [hp1,hn1] at h;cases h
       | some sn=>
        rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
        have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
        have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
        rw [<-p2];apply x7 l sy
        have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
         have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
         exact hg _ (p2 ..▸nk)
        exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp (ha x hx);exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa9 hn1))
   · rw [e2,bct] at h;cases h
 · rw [e1,bct] at h;cases hg:aa8 (toC16 t.cuts) hi with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;exact v0 (ht'.1 ct (aa9 hg)) h
theorem ad2 {R T t k nx s x y kR o u v p q hs ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q hs=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m hs' hs'' ex},ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl p q a b z u v m (some hs')=some hs''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m hs' hs'' ex hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    cases hs' with | nil=>cases br | cons hi _=>dsimp only at br;cases ok:ab0 C pq a b z u v hi;rw [ok] at br;cases br;exact ad0 ht hn nk ok
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {hs1 hs2},uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) p q (some hs1)=some hs2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz hs1 hs2 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp hs';exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨_,g3,c4⟩:=ab2x h4;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,_,c1⟩:=ab2x g1
  cases u<;>cases v
  · exact cbr (ac4 hkR kz) (ep false false) c4
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨_,g3,r4⟩:=ab4x hpk;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,_,r1⟩:=ab4x g1
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {c:q0} {rl:Nat} {s P Q:LN} {x:N4}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 c rl s x p ws ww (ab1 ws) pk hs=some ho->∀ w ∈ ws,ac9 c rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hw;cases hw
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo w hw;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases pe:ab4 c rl s x hd (Nat.lor pk sf) p q hs with | none=>rw [pe] at hgo;cases hgo | some hs1=>
     rw [pe] at hgo;dsimp only at hgo
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,hs,hs1,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) w hw
       exact ⟨a,b,k,h1,h2,p'.trans (by rw [mp];exact perm_middle.symm),k',e'⟩
theorem ad4 {c:q0} {rl:Nat} {s P Q:LN}:∀ (ws:L N4) (ww p:LN) (pk:Nat) (hs ho:LN),ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 c rl s p ws ww (ab1 ws) pk hs=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 c rl s P Q (p++ws.map Prod.fst) x y\/ac8 c rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk hs ho hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st:ab1 tl with | nil=>exact False.elim (ab1n tl st) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st]] at hgo;dsimp only at hgo
    cases bk0:ab5 c rl s hd p tl q (sf::sfs) pk hs with | none=>rw [bk0] at hgo;cases hgo | some hs1=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 c rl s hd p tl q (ab1 tl) pk hs=some hs1:=st▸bk0
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk y hy';exact .inl ⟨a,b,k,h1,h2,(Perm.cons x.1 p').trans hm,k',e'⟩
     · obtain ⟨a,b,k,h1,h2,p',k',e'⟩:=ad3 tl q p pk hs hs1 hq htl hkP bk x hx';exact .inr ⟨a,b,k,h1,h2,(Perm.cons y.1 p').trans hm,k',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) hs1 ho hq htl (ac6 (hws hd (.head _)) hkP) (st▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩) (fun ⟨a,b,k,h1,h2,p',k',e'⟩=>⟨a,b,k,h1,h2,p'.trans hm,k',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (h:ab8 (q1 t k nx) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=an.mpr ⟨x,hx,Nat.beq_refl x⟩;rw [pr.2] at this;cases this
   let N:=t.xts.length;let wi:=s.map (ab7 (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) (z7 N t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
   have fst:wi.map Prod.fst=s:=by rw [map_map];exact (map_congr_left fun _ _=>rfl).trans (map_id s)
   have hwi:∀ x ∈ wi,ac2 t.mts t.xts x:=fun x hx=>by
    obtain ⟨w,hw,rfl⟩:=mm.mp hx;unfold ab7
    have hu:=aa1 N w t.mts;have q1:aa0 1 2 w (t.xts.map (Nat.pow 2))<2^N:=by simpa only [Nat.mul_one] using aa1 1 w t.xts
    have hv:=z8 N t.mts.length _ q1
    refine ⟨hu,hv,Nat.xor_lt_two_pow hu hv,lt w hw,fun i j hi hj=>?_⟩
    have eu:=aa2 N w t.mts i j hi hj
    have ev:(Nat.mul (aa0 1 2 w (t.xts.map (Nat.pow 2))) (z7 N t.mts.length)).testBit (i*N+j)=w.testBit t.xts[j]:=by rw [z9 N t.mts.length _ q1 i j hi hj];simpa only [Nat.mul_one,Nat.add_zero] using aa2 1 w t.xts j 0 hj Nat.zero_lt_one
    exact ⟨eu,ev,by rw [n4,eu,ev]⟩
   intro k' hk run;cases k' with
   | zero=>exact Tm (run.1.mem_iff.mpr (.head _))
   | succ k'=>
    obtain ⟨a',b',r',d,u,v,hd,hp,_,_,_,fr,_,_,_,tl⟩:=run
    have hpr:=b9 tl _ (.head _);have hl:(a8 d a' b'::b2 u a' (b2 v b' r')).length<=k+1:=Nat.le_trans (c0 tl) (by omega)
    obtain ⟨a,ha,rfl⟩:=mm.mp (hp.mem_iff.mp (.head _));obtain ⟨c,hc,rfl⟩:=mm.mp (hp.mem_iff.mp (.tail _ (.head _)))
    have ac:a≠c:=fun e=>(nc.mp (hp.nodup_iff.mpr ndW)).1 (e▸.head _)
    rw [<-fst] at ha hc;obtain ⟨xa,hxa,ea⟩:=mm.mp ha;obtain ⟨xc,hxc,ec⟩:=mm.mp hc
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hpk) k' (by omega) tl
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 hs ho fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC16 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 at h;rw [bta] at h
 have lp:∀ (Ws:L LN) hs,k7b_0 (q1 t k nt) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0 at hl;cases h1:ab8 (q1 t k nt) T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ad9s:Nat->Nat->LN->LN | 0,w,r=>w::r | k+1,w,r=>Nat.mod w 16::ad9s k (Nat.div w 16) r
def ad9:LN->LN | []=>[] | w::ws=>ad9s 15 w (ad9 ws)
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
def ae1n:Nat->Nat->LN->Option (Nat×LN) | 0,a,r=>some (a,r) | k+1,a,x::r=>ae1n k (Nat.add x (Nat.mul 16 a)) r | _,_,[]=>none
def ae1 (pl:L LN) (pv:Nat):Nat->LN->LN->LN
 | 0,_,a=>a.reverse | _+1,[],a=>a.reverse
 | n+1,b::bs,a=>
  if Nat.blt b 11 then let h:=ad8 pl b;ae1 pl h n bs (h::a)
  else if Nat.blt b 14 then match bs with | x::r=>let h:=ad8 pl (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x));ae1 pl h n r (h::a) | []=>a.reverse
  else if Nat.beq b 14 then match bs with | r::rs=>if Nat.beq r 15 then match rs with | r0::r1::r2=>ae1 pl pv n r2 (ae0 pv (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) a) | _=>a.reverse else ae1 pl pv n rs (ae0 pv (Nat.add r 2) a) | []=>a.reverse
  else match bs with
  | c::rs=>
   if Nat.blt c 13 then match rs with | b2::r2=>let h:=ad8 pl (Nat.add 59 (Nat.add (Nat.mul 16 c) b2));ae1 pl h n r2 (h::a) | []=>a.reverse
   else match ae1n (if Nat.beq c 13 then 3 else if Nat.beq c 14 then 4 else 6) 0 rs with | some (h,r2)=>ae1 pl h n r2 (h::a) | none=>a.reverse
  | []=>a.reverse
def decHints (pl:L LN) (tk:Nat) (ws:LN):LN:=ae1 pl 0 tk (ad9 ws) []
def fOf (T:Nat) (x:Fin 6->B):B:=T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ae2 (T:Nat):Nat:=if T.testBit 0 then T^^^m5 else T
def ae3:L a3:=o1 [0,1,2,3,4,5]
def ae4 (r:a4) (i:Fin 6):B:=c1 r (ae3.getD i.val a5)
theorem ae5:∀ p:a4,PEqualNP.MetaComplexity.tableIndex (fun i:Fin 6=>(p:Nat).testBit i)=p:=fun p=>by
 unfold PEqualNP.MetaComplexity.tableIndex;rw [Fin.sum_univ_six]
 have hb:∀ k:Nat,(if p.val.testBit k=true then 2^k else 0)=(p.val/2^k%2)*2^k:=fun k=>by
  rw [Nat.testBit,Nat.shiftRight_eq_div_pow,Nat.and_comm,Nat.and_one_is_mod]
  rcases m2o (p.val/2^k) with h | h<;>rw [h];simp only [bne_self_eq_false,bf,↓reduceIte,Nat.zero_mul];exact (Nat.one_mul _).symm
 simp only [Fin.val_zero,Fin.val_one,Fin.val_two,show (3:Fin 6).val=3 from rfl,show (4:Fin 6).val=4 from rfl,show (5:Fin 6).val=5 from rfl,hb];have:=p.isLt;omega
theorem ae7 (T:Nat) (r:a4):c1 r (m4 T)=fOf T (ae4 r):=by
 have eq:ae4 r=fun i:Fin 6=>r.val.testBit i.val:=funext ((by decide+kernel:∀ (r:a4) (i:Fin 6),ae4 r i=r.val.testBit i.val) r)
 rw [n1];unfold fOf;rw [eq,ae5 r]
theorem ae8 (C:Circuit) (h:PEqualNP.MetaComplexity.FanInTwo C) (i:Nat) (r:a4):c1 r ((d8 C.gates ae3).getD i a5)=(C.wires (ofFn (ae4 r))).getD i false:=by
 have hs:ofFn (ae4 r)=ae3.map (c1 r):=by change ofFn (c1 r ∘ fun i:Fin 6=>ae3.getD i.val a5)=_;rw [<-map_ofFn];rfl
 rw [<-f2,f4 _ _ _ (fun g hg=>(h g hg).1),hs];rfl
def ae9 (b0 b1 b2 b3 b4 b5:B):a4:=⟨((bif b0 then 1 else 0)+(bif b1 then 2 else 0)+(bif b2 then 4 else 0)+(bif b3 then 8 else 0)+(bif b4 then 16 else 0)+(bif b5 then 32 else 0))%64,Nat.mod_lt _ (by decide)⟩
theorem af0:∀ (b0 b1 b2 b3 b4 b5:B) (i:Fin 6),ae4 (ae9 b0 b1 b2 b3 b4 b5) i=(match i with | ⟨0,_⟩=>b0 | ⟨1,_⟩=>b1 | ⟨2,_⟩=>b2 | ⟨3,_⟩=>b3 | ⟨4,_⟩=>b4 | ⟨5,_⟩=>b5):=by decide+kernel
theorem witOK_sound {C:Circuit} {T:Nat} (h:PEqualNP.MetaComplexity.FanInTwo C) (heq:((d8 C.gates ae3).getD C.output a5==m4 T)=true):∀ x:Fin 6->B,C.eval (ofFn x)=fOf T x:=fun x=>by
 have hs:ae4 (ae9 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))=x:=funext fun i=>by rw [af0];match i with | ⟨0,_⟩=>rfl | ⟨1,_⟩=>rfl | ⟨2,_⟩=>rfl | ⟨3,_⟩=>rfl | ⟨4,_⟩=>rfl | ⟨5,_⟩=>rfl
 rw [<-hs];change (C.wires (ofFn (ae4 _))).getD C.output false=_;rw [<-ae8 C h C.output _,eq_of_beq heq,ae7]
def af1 (a b:L B):Prop:=a.length=b.length/\∀ i,a.getD i false=true->b.getD i false=true
def af2 (w:L B) (g:Gate):L B:=w++[g.op.eval (g.inputs.map (w.getD · false))]
theorem af3 {a b:L B} {u v:B} (h:af1 a b) (hv:u=true->v=true):af1 (a++[u]) (b++[v]):=
 ⟨by simp only [length_append,lc,length_nil,h.1],fun i hi=>by
  simp only [gd] at hi ⊢;by_cases hl:i<a.length
  · rw [getElem?_append_left hl] at hi;rw [getElem?_append_left (h.1▸hl)];exact h.2 i (by simpa only [gd] using hi)
  · rw [getElem?_append_right (Nat.le_of_not_lt hl)] at hi;rw [getElem?_append_right (h.1▸Nat.le_of_not_lt hl),<-h.1];cases e:i - a.length with | zero=>rw [e] at hi;exact hv hi | succ=>rw [e] at hi;cases hi⟩
theorem af4 {a b:L B} {g:Gate} (hg:G3 g) (hn:e8 g=false) (h:af1 a b):af1 (af2 a g) (af2 b g):=af3 h fun hv=>by
 simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at hg
 rcases hg with e | e | e<;>rw [e] at hv ⊢
 · simp only [GateOp.eval,ae,mm,id_eq] at hv ⊢;rintro _ ⟨i,hi,rfl⟩;exact h.2 i (hv _ ⟨i,hi,rfl⟩)
 · simp only [GateOp.eval,an,mm,id_eq] at hv ⊢;obtain ⟨_,⟨i,hi,rfl⟩,h1⟩:=hv;exact ⟨_,⟨i,hi,rfl⟩,h.2 i h1⟩
 · simp only [e8,e,Bool.true_eq_false] at hn
theorem af6 (qs:L Gate) (lq:∀ q ∈ qs,G3 q) (h0:qs.countP e8=0):∀ x y,af1 x y->af1 (qs.foldl af2 x) (qs.foldl af2 y):=by
 induction qs with
 | nil=>exact fun _ _ h=>h
 | cons q _ ih=>intro x y h;have hn:e8 q=false:=Bool.eq_false_iff.mpr (countP_eq_zero.mp h0 q (.head _));exact ih (fun r hr=>lq r (.tail _ hr)) (by rw [countP_cons,hn] at h0;exact h0) _ _ (af4 (lq q (.head _)) hn h)
theorem af5 (gs:L Gate) (lg:∀ g ∈ gs,G3 g) (hc:gs.countP e8<=1):
  ∀ a0 a1 a2 a3,af1 a0 a1->af1 a1 a2->af1 a2 a3->af1 (gs.foldl af2 a0) (gs.foldl af2 a1)\/af1 (gs.foldl af2 a2) (gs.foldl af2 a3):=by
 induction gs with
 | nil=>exact fun _ _ _ _ h _ _=>.inl h
 | cons g gs ih=>
  intro a0 a1 a2 a3 h01 h12 h23;have g0:=lg g (.head _);have lt:=fun q hq=>lg q (.tail _ hq)
  cases hn:e8 g
  · exact ih lt (by rw [countP_cons,hn] at hc;exact hc) _ _ _ _ (af4 g0 hn h01) (af4 g0 hn h12) (af4 g0 hn h23)
  · have hz:gs.countP e8=0:=by rw [countP_cons,hn] at hc;simp only [↓reduceIte] at hc;omega
    have e:g.op=GateOp.not:=by cases ho:g.op<;>simp only [e8,ho] at hn<;>first | rfl | cases hn
    cases v1:g.op.eval (g.inputs.map (a1.getD · false))
    · right;refine af6 gs lt hz _ _ (af3 h23 fun v2=>False.elim ?_)
      rw [e] at v1 v2;cases hin:g.inputs with | nil=>rw [hin] at v1;cases v1 | cons i _=>simp only [hin,mp,headD_cons,GateOp.eval,bn,Bool.not_eq_false'] at v1 v2;rw [h12.2 i v1] at v2;cases v2
    · exact .inl (af6 gs lt hz _ _ (af3 h01 fun _=>v1))
theorem g6 (gs:L Gate) (w:L a3) (lg:∀ g ∈ gs,F2 g) {rt p bk} (hp:g4 rt p bk) (hw:∀ v ∈ w,g2 bk (h8 v)):
  ∃ q bk',q<=p+gs.countP (!e8 ·)/\g4 rt q bk'/\∀ v ∈ d8 gs w,g2 bk' (h8 v):=by
 induction gs generalizing w p bk with
 | nil=>exact ⟨p,bk,Nat.le_add_right ..,hp,hw⟩
 | cons g gs ih=>
  have gg:∀ i,g2 bk (h8 (w.getD i a5)):=fun i=>by rw [gd];cases h:w[i]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact hw a (mem_of_getElem? h)
  have st:∃ q0 b0,q0<=p+(if e8 g then 0 else 1)/\g4 rt q0 b0/\g2 b0 (h8 (d7 w g))/\∀ v,g2 bk v->g2 b0 v:=by
   obtain ⟨o,l⟩:=g;obtain ⟨ho,hl⟩:=lg ⟨o,l⟩ (.head _);simp only [G3,Set.mem_insert_iff,Set.mem_singleton_iff] at ho
   have pr (d:B):∃ q0 b0,q0<=p+1/\g4 rt q0 b0/\g2 b0 (h8 ((l.map (w.getD · a5)).foldr (d4 d) (if d then a5 else a6)))/\∀ v,g2 bk v->g2 b0 v:=by
    have un (v:a3):d4 d v (if d then a5 else a6)=v:=c6 fun i=>by cases d<;>simp only [bf,if_,it_,d5,c3,c2,bat,bof]
    match l with
    | []=>exact ⟨p,bk,by omega,hp,.inr (.inl ⟨!d,funext fun i=>by cases d;exact c3 i;exact c2 i⟩),fun _ h=>h⟩
    | [i]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p,bk,by omega,hp,gg i,fun _ h=>h⟩
    | [i,j]=>simp only [mp,map_nil,foldr_cons,foldr_nil,un];exact ⟨p+1,_,Nat.le_refl _,⟨d,bk,_,_,hp,gg i,gg j,rfl⟩,by rw [show h8 (d4 d (w.getD i a5) (w.getD j a5))=f7 d (h8 (w.getD i a5)) (h8 (w.getD j a5)) from funext fun r=>by simp only [h8,d5,f7];cases d<;>rfl];exact .inl (.head _),fun _=>h3 _⟩
    | _::_::_::_=>simp only [lc] at hl;omega
   rcases ho with rfl | rfl | rfl;exact pr false;exact pr true
   refine ⟨p,bk,Nat.le_refl _,hp,?_,fun _ h=>h⟩
   cases l with | nil=>exact .inr (.inl ⟨true,funext fun i=>by change c1 i (a7 a5)=true;rw [c4,c2];rfl⟩) | cons i _=>rw [show h8 (d7 w ⟨.not,i::_⟩)=f6 (h8 (w.getD i a5)) from funext fun r=>c4 r _];exact h1 (gg i)
  obtain ⟨q0,b0,hq0,hp0,hz,inc⟩:=st
  obtain ⟨q,bk',hq,hp',fin⟩:=ih (w++[d7 w g]) (fun a ha=>lg a (.tail _ ha)) hp0 fun v hv=>(ma.mp hv).elim (fun h=>inc _ (hw v h)) (ms.mp ·▸hz)
  exact ⟨q,bk',by rw [countP_cons];cases hn:e8 g<;>simp only [hn,bnt,bnf,bf,it_,if_] at hq0 ⊢<;>omega,hp',fin⟩
def af9 (T p0 p1 p2 p3:Nat):B:=Nat.blt p0 64&&Nat.blt p1 64&&Nat.blt p2 64&&Nat.blt p3 64&&Nat.beq (Nat.land p0 p1) p0&&Nat.beq (Nat.land p1 p2) p1&&Nat.beq (Nat.land p2 p3) p2&&T.testBit p0&& !(T.testBit p1)&&T.testBit p2&& !(T.testBit p3)
theorem tooSmall_two_not {T Tp V p0 p1 p2 p3:Nat} {E} (hTp:Nat.beq (ae2 T) Tp=true) (hnm:af9 T p0 p1 p2 p3=true) (_ :baseOK Tp [0,1,2,3,4,5] E=true) (hf:LowN true [0,1,2,3,4,5] Tp (V - 2)) {t:Nat} (h:PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt:t<V):False:=by
 have teq:(if T.testBit 0 then T^^^m5 else T)=Tp:=be hTp
 simp only [af9,ba,bl,bn] at hnm
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0,hp1⟩,hp2⟩,hp3⟩,h01⟩,h12⟩,h23⟩,ht0⟩,ht1⟩,ht2⟩,ht3⟩:=hnm
 obtain ⟨C,lg,hs,cor⟩:=h;change C.gates.length<=t at hs
 have lei:∀ (p q:Nat),Nat.beq (Nat.land p q) p=true->af1 (ofFn fun j:Fin 6=>p.testBit j) (ofFn fun j:Fin 6=>q.testBit j):=fun p q hle=>
  ⟨by simp only [length_ofFn],fun i hi=>by simp only [gd,List.getElem?_ofFn] at hi ⊢;split at hi;rename_i hl;simp only [hl,↓reduceDIte,Option.getD_some] at hi ⊢;have he:=congrArg (·.testBit i) (be hle);rw [n2,hi,bta] at he;exact he;cases hi⟩
 have n2c:2<=C.gates.countP e8:=Classical.byContradiction fun h2=>by
  have eb:∀ p (hp:p<64),(C.gates.foldl af2 (ofFn fun i:Fin 6=>p.testBit i)).getD C.output false=T.testBit p:=fun p hp=>by change C.eval _ =_;rw [cor];unfold fOf;have:=ae5 ⟨p,hp⟩;simp only at this;rw [this]
  rcases af5 C.gates (fun g hg=>(lg g hg).1) (by omega) _ _ _ _ (lei p0 p1 h01) (lei p1 p2 h12) (lei p2 p3 h23) with hm | hm
  · have h1:=hm.2 C.output ((eb p0 hp0).trans ht0);rw [eb p1 hp1,ht1] at h1;cases h1
  · have h1:=hm.2 C.output ((eb p2 hp2).trans ht2);rw [eb p3 hp3,ht3] at h1;cases h1
 have sm:∀ gs:L Gate,gs.countP e8+gs.countP (!e8 ·)=gs.length:=fun gs=>by induction gs with | nil=>rfl | cons g _ ih=>rw [countP_cons,countP_cons];cases e8 g<;>simp only [bf,bnf,bnt,it_,if_,lc]<;>omega
 have hsp:=sm C.gates;have g0':g4 (ae3.map h8) 0 (ae3.map h8):=rfl
 obtain ⟨q,bk,hq,bt,all⟩:=g6 C.gates ae3 lg g0' fun v hv=>.inl (m3m hv)
 have hT:g2 bk (h8 (m4 T)):=by
  rw [<-show (d8 C.gates ae3).getD C.output a5=m4 T from BitVec.eq_of_getLsbD_eq fun j hj=>(ae8 C lg C.output ⟨j,hj⟩).trans ((cor (ae4 ⟨j,hj⟩)).trans (ae7 T ⟨j,hj⟩).symm),gd]
  cases h:(d8 C.gates ae3)[C.output]? with | none=>exact .inr (.inl ⟨false,funext c2⟩) | some a=>exact all a (mem_of_getElem? h)
 have hit:g2 bk (h8 (m4 Tp)):=by
  rw [<-teq];cases hb0:T.testBit 0
  · exact hT
  · rw [show h8 (m4 (if true=true then T^^^m5 else T))=f6 (h8 (m4 T)) from funext fun r=>by change c1 r (m4 (T^^^m5))= !(c1 r (m4 T));rw [n1,n1,Nat.testBit_xor,show m5.testBit r.val=true by revert r;decide+kernel];cases T.testBit r.val<;>rfl];exact h1 hT
 have:=hf rfl q bk bt hit;omega
end
def w0:=0xcccccccccccccccc
def w1:=0xf0f0f0f0f0f0f0f0
def w2:=0xaaaaaaaaaaaaaaaa
def w3:=0xff00ff00ff00ff00
def w4:=0xffff0000ffff0000
def w5:=0xffffffff00000000
def w6:=0x3300330033003300
def w7:=0xffccffccffccffcc
def w8:=0xffffffffcccccccc
def w9:=0xfcfcfcfcfcfcfcfc
def w10:=0x3333333300000000
def w11:=0x3030303030303030
def w12:=0xaa00aa00aa00aa00
def w13:=0xccffccffcccccccc
def w14:=0xccffccff00000000
def w15:=0xff00ff00000000
def w16:=0xffffffff33003300
def w17:=0xaa88aa88aa88aa88
def w18:=0x5500550055005500
def w19:=0xffccffcc00000000
def w20:=0xff00ff0000000000
def w21:=0xffccffcccccccccc
def w22:=0xffffffffff00ff00
def w23:=0x88888888aaaaaaaa
def w24:=0x88aa88aa88aa88aa
def w25:=0xff00ff00
def w26:=0x4444444444444444
def w27:=0x3333333333003300
def w28:=0xaa00aa00aa00aa
def w29:=0xf000f000f000f00
def w30:=0xeeeeeeeeeeeeeeee
def w31:=0xf0f00000f0f00000
def w32:=0xaaaaaaaa00000000
def w33:=0xffaaffaaffaaffaa
def w34:=0xa8a8a8a8a8a8a8a8
def w35:=0xbbaabbaabbaabbaa
def w36:=0xcc00cc00cc00cc00
def w37:=0x7700770077007700
def w38:=0xf000f000f000f000
def w39:=0xf0f00000f0f0000
def w40:=0x2222222222222222
def w41:=0xaaaaaaaa
def w42:=0x33003300
def w43:=0xcf00cf00cf00cf00
def w44:=0xccccccccffccffcc
def w45:=0xeecceecceecceecc
def w46:=0xffffffffaa00aa00
def w47:=0xaaaaaaaa22002200
def w48:=0xaaaaaaaaaa00aa00
def w49:=0x8888888888888888
def w50:=0xa0a0a0a0a0a0a0a0
def w51:=0xcceecceecceeccee
def w52:=0xfc00fc00fc00fc00
def w53:=0xbbbbbbbbaaaaaaaa
def w54:=0xcccccccc00000000
def w55:=0xffccffcc
def w56:=0xf000f000f000f0
def w57:=0x5555555500000000
def w58:=0xcc00cc00cc00cc
def w59:=0x5454545454545454
def w60:=0xff00ff00cc00cc00
def w61:=0xfff0fff0fff0fff0
def w62:=0x3300330000000000
def w63:=0x5050505050505050
def w64:=0x5577557700000000
def w65:=0x7777777700000000
def w66:=0xff30ff30ff30ff30
def w67:=0x33333333cccccccc
def w68:=0xddffddffcccccccc
def w69:=0xa0a0a0a0a0a0a0a
def w70:=0x3333333322002200
def w71:=0xcfcccfcccfcccfcc
def w72:=0xfcccfcccfcccfccc
def w73:=0x33003300000000
def w74:=0x2200220022002200
def w75:=0xfafafafafafafafa
def w76:=0xcccccccc
def w77:=0x55ff55ff00000000
def w78:=0xccffccff33003300
def w79:=0xee00ee00ee00ee00
def w80:=0xccff0000ffff0000
def w81:=0xddccddccddccddcc
def w82:=0xeeeeeeeecccccccc
def w83:=0xfcecfcecfcecfcec
def w84:=0x33003333003300
def w85:=0xff00ff00cc00cc
def w86:=0xc0c0c0c0c0c0c0c
def w87:=0xbb00bb00bb00bb00
def w88:=0xcc00cc00ff00ff00
def w89:=0xecececececececec
def w90:=0xeeeeeeee00000000
def w91:=0xffffffffaa88aa88
def w92:=0xffffffffaaaaaaaa
def w93:=0xffffffffffccffcc
def w94:=0xfc00fc00fc00fc
def w95:=0x88aa88aaaaaaaaaa
def w96:=0xccfcccfcccfcccfc
def w97:=0xf3f0f3f0f0f0f0f0
def w98:=0xffffffff88888888
def w99:=0xaa00aa00
def w100:=0xff00ffff00ff00
def w101:=0x5555555511001100
def w102:=0xaaa0aaa0aaa0aaa0
def w103:=0xaaaaaaaa00aa00aa
def w104:=0xaaaaaaaa88888888
def w105:=0xc0c0c0c0c0c0c0c0
def w106:=0xdcdcdcdcdcdcdcdc
def w107:=0xf0a0f0a0f0a0f0a0
def w108:=0xfca8fca8fca8fca8
def w109:=0xff00ff0055005500
def w110:=0xff88ff88ff88ff88
def w111:=0xffffffff00aa00aa
def w112:=0xee00ee00ee00ee
def w113:=0x30f030f030f030f0
def w114:=0x3322332233223322
def w115:=0x33cc33cc33cc33cc
def w116:=0x88888888aa88aa88
def w117:=0x88bb88bbaaaaaaaa
def w118:=0xaaaaaaaaeeeeeeee
def w119:=0xbbbbbbbbaa88aa88
def w120:=0xcececececececece
def w121:=0xfcf0fcf0fcf0fcf0
def w122:=0xff000000ff000000
def w123:=0xff00ff00aa00aa00
def w124:=0xff33ff33ff00ff00
def w125:=0xff55ff5500000000
def w126:=0xffa0ffa0ffa0ffa0
def w127:=0xffffffff88aa88aa
def w128:=0xaa00aaaaaaaaaa
def w129:=0x33003300ff00ff00
def w130:=0x55005500ff00ff00
def w131:=0x8888888822222222
def w132:=0xcccccccceeeeeeee
def w133:=0xcf8acf8acf8acf8a
def w134:=0xdd00dd00dd00dd00
def w135:=0xff00ff0033003300
def w136:=0xff50ff50ff50ff50
def w137:=0xffffffff22002200
def w138:=0x22222222
def w139:=0xcceeccee
def w140:=0xeeeeeeee
def w141:=0xcc00cccccccccc
def w142:=0x300030003000300
def w143:=0x3000300030003000
def w144:=0x3330333033303330
def w145:=0x5510551055105510
def w146:=0x55445544ffccffcc
def w147:=0x5550555055505550
def w148:=0x5f005f005f005f00
def w149:=0x7744774455445544
def w150:=0x7755775500000000
def w151:=0x7777777722002200
def w152:=0x88aa88aa88888888
def w153:=0x8a8a8a8a8a8a8a8a
def w154:=0xaa00aa00aaaaaaaa
def w155:=0xaaaaaaaaaa88aa88
def w156:=0xaf00af00af00af00
def w157:=0xc0f0c0f0c0f0c0f0
def w158:=0xcccccccc33003300
def w159:=0xcceeccee00000000
def w160:=0xccffccffffccffcc
def w161:=0xdfccdfccdfccdfcc
def w162:=0xf3f0f3f0f3f0f3f0
def w163:=0xf500f500f500f500
def w164:=0xff0aff0aff0aff0a
def w165:=0xff22ff22ff22ff22
def w166:=0xffa8ffa8ffa8ffa8
def w167:=0xaa88aa88
def w168:=0x77007700000000
def w169:=0xfa00fa00fa00fa
def w170:=0xff00ffcccccccc
def w171:=0xb0a0b0a0b0a0b0a
def w172:=0xf0a0f0a0f0a0f0a
def w173:=0xf0f0f0f0f0c0f0c
def w174:=0x30ba30ba30ba30ba
def w175:=0x33003300cccccccc
def w176:=0x3310331033103310
def w177:=0x3311331100000000
def w178:=0x3f003f003f003f00
def w179:=0x4444444455445544
def w180:=0x44444444eeeeeeee
def w181:=0x54fc54fc54fc54fc
def w182:=0x5544554455445544
def w183:=0x55555555aaaaaaaa
def w184:=0x55aa55aa55aa55aa
def w185:=0x5700570057005700
def w186:=0x7530753075307530
def w187:=0x7722772277227722
def w188:=0x88ff88ff00000000
def w189:=0xaa00aa0000000000
def w190:=0xaa20aa20aa20aa20
def w191:=0xaa22aa22aa22aa22
def w192:=0xaaaaaaaa22222222
def w193:=0xaaccaaccaaccaacc
def w194:=0xaaeeaaeeaaeeaaee
def w195:=0xab00ab00ab00ab00
def w196:=0xb0a0b0a0b0a0b0a0
def w197:=0xb8a8b8a8b8a8b8a8
def w198:=0xbabababababababa
def w199:=0xbba8bba8bba8bba8
def w200:=0xbbbbbbbb00000000
def w201:=0xbbbbbbbbaa00aa00
def w202:=0xcc33cc33ff00ff00
def w203:=0xeeeeeeeecceeccee
def w204:=0xf030f030f030f030
def w205:=0xf0fcf0fcf0fcf0fc
def w206:=0xf300f300f300f300
def w207:=0xff00ff00cccccccc
def w208:=0xffccffcc55445544
def w209:=0xffccffccddccddcc
def w210:=0xffff0000ffcc0000
def w211:=0xffffffff77007700
def w212:=0xffffffffcceeccee
def w213:=0xeecceecc
def w214:=0xff000000
def w215:=0xcc00ccffccffcc
def w216:=0xff00ff00880088
def w217:=0xff00ff33cc33cc
def w218:=0xc0f00000f0f0000
def w219:=0xff00ff00ff00ff0
def w220:=0x1100110011001100
def w221:=0x2200220022222222
def w222:=0x2222222200000000
def w223:=0x3232323232323232
def w224:=0x33ff33ff33003300
def w225:=0x4455445511001100
def w226:=0x44ff44ff00000000
def w227:=0x4c4c4c4c4c4c4c4c
def w228:=0x5500550077007700
def w229:=0x55ff55ff44cc44cc
def w230:=0x7070707070707070
def w231:=0x7750775077507750
def w232:=0x7754775477547754
def w233:=0x8888888888aa88aa
def w234:=0xa8fca8fca8fca8fc
def w235:=0xaa000000aa000000
def w236:=0xaa00aa00ff00ff00
def w237:=0xaa880000aa880000
def w238:=0xaa88aa8800000000
def w239:=0xaa88aa88aaaaaaaa
def w240:=0xaaaaaaaa88aa88aa
def w241:=0xb0b0b0b0b0b0b0b0
def w242:=0xba30ba30ba30ba30
def w243:=0xccaaccaaccaaccaa
def w244:=0xccffccffcc00cc00
def w245:=0xccffccffff00ff00
def w246:=0xddffddff00000000
def w247:=0xeecceecccccccccc
def w248:=0xeeeeeeeeeecceecc
def w249:=0xf8f8f8f8f8f8f8f8
def w250:=0xfa00fa00fa00fa00
def w251:=0xfc54fc54fc54fc54
def w252:=0xfeccfeccfeccfecc
def w253:=0xff0cff0cff0cff0c
def w254:=0xff44ff4444444444
def w255:=0xff44ff44ff44ff44
def w256:=0xff54ff54ff54ff54
def w257:=0xff55ff55cc44cc44
def w258:=0xff8aff8aff8aff8a
def w259:=0xffc0ffc0ffc0ffc0
def w260:=0xffddffddcccccccc
def w261:=0xffffffff55005500
def w262:=0xffffffffbb00bb00
def w263:=0xf000f00
def w264:=0xffaaffaa
def w265:=0x220022aaaaaaaa
def w266:=0x33003322002200
def w267:=0xaa00aa22aa22aa
def w268:=0xba00ba00ba00ba
def w269:=0xcc00cccc00cc00
def w270:=0xee00ee00cc00cc
def w271:=0xee00eeeeeeeeee
def w272:=0xff00ff00aa00aa
def w273:=0xff00ff33003300
def w274:=0xff00ffaa00aa00
def w275:=0xff00ffaaaaaaaa
def w276:=0x302030203020302
def w277:=0x330033003300330
def w278:=0x700070007000700
def w279:=0x702070207020702
def w280:=0xa000a000a000a00
def w281:=0xa080a080a080a08
def w282:=0xace0ace0ace0ace
def w283:=0xc0f0c0f0f0c0f0c
def w284:=0xc0fccff0f0cffcc
def w285:=0xcae0cae0cae0cae
def w286:=0xe0f0e0f0e0c0e0c
def w287:=0xeee0eee0eee0eee
def w288:=0xf080f080f080f08
def w289:=0xf0c0f0c0f0c0f0c
def w290:=0xfaa0faa0faa0faa
def w291:=0xfcc0fcc0fcc0fcc
def w292:=0x1133113300000000
def w293:=0x11ff11ff00000000
def w294:=0x1300130013001300
def w295:=0x2222222222002200
def w296:=0x22f222f222f222f2
def w297:=0x2300230023002300
def w298:=0x2f222f222f222f22
def w299:=0x3020302030203020
def w300:=0x3100310031003100
def w301:=0x3200320032003200
def w302:=0x32fa32fa32fa32fa
def w303:=0x33003300cc00cc00
def w304:=0x3302330233023302
def w305:=0x33113311cceeccee
def w306:=0x3320332033203320
def w307:=0x3333333300220022
def w308:=0x33333333ff00ff00
def w309:=0x33aa33aa33aa33aa
def w310:=0x33bb33bb00aa00aa
def w311:=0x33f033f033f033f0
def w312:=0x33ff33ff00000000
def w313:=0x3b0a3b0a3b0a3b0a
def w314:=0x3f2a3f2a3f2a3f2a
def w315:=0x4444444444cc44cc
def w316:=0x44444444ee44ee44
def w317:=0x44444444eecceecc
def w318:=0x44444444ff44ff44
def w319:=0x4454445444544454
def w320:=0x44ee44ee44ee44ee
def w321:=0x44f444f444f444f4
def w322:=0x44ff44ff44444444
def w323:=0x4f444f444f444f44
def w324:=0x50dc50dc50dc50dc
def w325:=0x5555555555005500
def w326:=0x55555555aa00aa00
def w327:=0x55555555ff00ff00
def w328:=0x55cc55cc55cc55cc
def w329:=0x55f055f055f055f0
def w330:=0x5d0c5d0c5d0c5d0c
def w331:=0x5f4c5f4c5f4c5f4c
def w332:=0x6644664466666666
def w333:=0x7000700070007000
def w334:=0x7020702070207020
def w335:=0x7350735073507350
def w336:=0x7454745474547454
def w337:=0x7500750075007500
def w338:=0x7710771077107710
def w339:=0x7770777077707770
def w340:=0x7777777777007700
def w341:=0x80f080f080f080f0
def w342:=0x8822882288228822
def w343:=0x88a888a888a888a8
def w344:=0x88aa88aa22aa22aa
def w345:=0x88aa88aaaa88aa88
def w346:=0x88f888f888f888f8
def w347:=0x88ff88ff88888888
def w348:=0x8aaa8aaa8aaa8aaa
def w349:=0x8baa8baa8baa8baa
def w350:=0x8f888f888f888f88
def w351:=0x99aa99aa99aa99aa
def w352:=0xa0eca0eca0eca0ec
def w353:=0xa8aaa8aaa8aaa8aa
def w354:=0xaa00aa0088008800
def w355:=0xaa00aa00aa22aa22
def w356:=0xaa00aa00cccccccc
def w357:=0xaaaaaaaa00220022
def w358:=0xaaaaaaaaeecceecc
def w359:=0xaaf0aaf0aaf0aaf0
def w360:=0xaaffaaff00000000
def w361:=0xaaffaaffaa00aa00
def w362:=0xabaaabaaabaaabaa
def w363:=0xae0cae0cae0cae0c
def w364:=0xaf8caf8caf8caf8c
def w365:=0xb3a0b3a0b3a0b3a0
def w366:=0xb8aab8aab8aab8aa
def w367:=0xba00ba00ba00ba00
def w368:=0xbaaabaaabaaabaaa
def w369:=0xbb33bb33aa00aa00
def w370:=0xbba0bba0bba0bba0
def w371:=0xbbb0bbb0bbb0bbb0
def w372:=0xbbbbbbbbbb00bb00
def w373:=0xbbeebbeebbeebbee
def w374:=0xc0eac0eac0eac0ea
def w375:=0xc3f0c3f0c3f0c3f0
def w376:=0xc4c4c4c4c4c4c4c4
def w377:=0xc8c8c8c8c8c8c8c8
def w378:=0xc8fac8fac8fac8fa
def w379:=0xcc00cc0033003300
def w380:=0xcccccccc00cc00cc
def w381:=0xcccccccceecceecc
def w382:=0xccccccccff00ff00
def w383:=0xcceecceeeeeeeeee
def w384:=0xccf0ccf0ccf0ccf0
def w385:=0xccfeccfeccfeccfe
def w386:=0xccff0000ffcc0000
def w387:=0xccffccff88008800
def w388:=0xcd00cd00cd00cd00
def w389:=0xce00ce00ce00ce00
def w390:=0xce0ace0ace0ace0a
def w391:=0xcf02cf02cf02cf02
def w392:=0xcf0acf0acf0acf0a
def w393:=0xcfcecfcecfcecfce
def w394:=0xcffccffccffccffc
def w395:=0xd5c0d5c0d5c0d5c0
def w396:=0xdc00dc00dc00dc00
def w397:=0xdc50dc50dc50dc50
def w398:=0xddccddccffccffcc
def w399:=0xddd0ddd0ddd0ddd0
def w400:=0xe0e0e0e0e0e0e0e0
def w401:=0xe0eee0eee0eee0ee
def w402:=0xeac0eac0eac0eac0
def w403:=0xeaeaeaeaeaeaeaea
def w404:=0xec00ec00ec00ec00
def w405:=0xeca0eca0eca0eca0
def w406:=0xee00ee00eeeeeeee
def w407:=0xee0eee0eee0eee0e
def w408:=0xee44ee44ee44ee44
def w409:=0xeecceecc00000000
def w410:=0xeecceecceeeeeeee
def w411:=0xeee0eee0eee0eee0
def w412:=0xeeeeeeee00ee00ee
def w413:=0xeeeeeeeeee00ee00
def w414:=0xeeff0000eecc0000
def w415:=0xeeffeeff22002200
def w416:=0xeeffeeffeecceecc
def w417:=0xefccefccefccefcc
def w418:=0xf080f080f080f080
def w419:=0xf0aaf0aaf0aaf0aa
def w420:=0xf0c0f0c0f0c0f0c0
def w421:=0xf0ccf0ccf0ccf0cc
def w422:=0xf222f222f222f222
def w423:=0xf3a2f3a2f3a2f3a2
def w424:=0xf444f444f444f444
def w425:=0xf4f4f4f4f4f4f4f4
def w426:=0xf5c4f5c4f5c4f5c4
def w427:=0xf7f0f7f0f7f0f7f0
def w428:=0xf888f888f888f888
def w429:=0xfa32fa32fa32fa32
def w430:=0xfac8fac8fac8fac8
def w431:=0xfc20fc20fc20fc20
def w432:=0xfca0fca0fca0fca0
def w433:=0xfdccfdccfdccfdcc
def w434:=0xff00ff00dd00dd00
def w435:=0xff00ff00ffccffcc
def w436:=0xff33ff3300000000
def w437:=0xff33ff3333003300
def w438:=0xff55ff55aa00aa00
def w439:=0xff77ff77aa00aa00
def w440:=0xff77ff77ff00ff00
def w441:=0xffaaffaa00000000
def w442:=0xffccffcc00cc00cc
def w443:=0xffccffccff00ff00
def w444:=0xffeeffeecceeccee
def w445:=0xffeeffeeffccffcc
def w446:=0xffffffff00cc00cc
def w447:=0xffffffff44444444
def w448:=0xffffffffcc00cc00
def w449:=0xffffffffee00ee00
def w450:=0xffffffffeecceecc
def w451:=0xffffffffff88ff88

def s0_T : Nat := 3327647950551526958
def s0_R : List Nat := [0,1,2]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ s ∈ s0_Z, SliceProp true s0_R s0_T s := fun _ h => by cases h
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4,8,32]
def s0_QM : List Nat := [1,16,64,128]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 15 4 4 16 4369 65535 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
def s0_P : List (List Nat) := []
def s0_d_2:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13744632839234567870
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
def s1_Z : List SliceD := []
theorem s1_Z_ok : ∀ s ∈ s1_Z, SliceProp true s1_R s1_T s := fun _ h => by cases h
def s1_C : List (Nat × List (Nat × Nat × Nat)) := []
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,128]
def s1_QM : List Nat := [1,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 0 0 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
def s1_P : List (List Nat) := [[0,1,2,3]]
def s1_d_1:=[[w26,w75],[w63,w30]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_1 : LevelN true s1_T 1 s1_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 0 []) s1_cfg (LevelN_nil true s1_T 0) rfl rfl (by decide +kernel)
def s1_x_1 := toC16 s1_d_1
theorem s1_n_1 : 2 = s1_d_1.length := rfl
def s1_d_2:=[[w26,w2,w1],[w63,w2,w0],[w2,w0,w75],[w2,w30,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_2 : LevelN true s1_T 2 s1_d_2 := levelStep_fast (nl := 2) (nx := s1_x_1) (decHints s1_P 4 [0x1010]) s1_cfg s1_l_1 s1_n_1 rfl (by decide +kernel)
def s1_x_2 := toC16 s1_d_2
theorem s1_n_2 : 4 = s1_d_2.length := rfl
def s1_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 4) (nx := s1_x_2) (decHints s1_P 4 [0x1203]) s1_cfg s1_l_2 s1_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
def s2_Z : List SliceD := []
theorem s2_Z_ok : ∀ s ∈ s2_Z, SliceProp true s2_R s2_T s := fun _ h => by cases h
def s2_C : List (Nat × List (Nat × Nat × Nat)) := []
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 0 0 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
def s2_P : List (List Nat) := [[0,1,2,3]]
def s2_d_1:=[[w0,w400],[w106,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_1 : LevelN true s2_T 1 s2_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 0 []) s2_cfg (LevelN_nil true s2_T 0) rfl rfl (by decide +kernel)
def s2_x_1 := toC16 s2_d_1
theorem s2_n_1 : 2 = s2_d_1.length := rfl
def s2_d_2:=[[w40,w0,w1],[w63,w0,w1],[w50,w0,w1],[w0,w30,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_2 : LevelN true s2_T 2 s2_d_2 := levelStep_fast (nl := 2) (nx := s2_x_1) (decHints s2_P 2 [1]) s2_cfg s2_l_1 s2_n_1 rfl (by decide +kernel)
def s2_x_2 := toC16 s2_d_2
theorem s2_n_2 : 4 = s2_d_2.length := rfl
def s2_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 4) (nx := s2_x_2) (decHints s2_P 4 [0x1203]) s2_cfg s2_l_2 s2_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 1880844493789993498
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ s ∈ s3_Z, SliceProp true s3_R s3_T s := fun _ h => by cases h
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [2,8,16]
def s3_QM : List Nat := [1,4,32,64,128]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 31 3 5 32 1057 32767 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
def s3_P : List (List Nat) := [[0,1,2,3]]
def s3_d_1:=[[w2,w241],[w403,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_1 : LevelN true s3_T 1 s3_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 0) rfl rfl (by decide +kernel)
def s3_x_1 := toC16 s3_d_1
theorem s3_n_1 : 2 = s3_d_1.length := rfl
def s3_d_2:=[[w11,w2,w1],[w26,w2,w1],[w2,w105,w1],[w2,w30,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 2) (nx := s3_x_1) (decHints s3_P 2 [16]) s3_cfg s3_l_1 s3_n_1 rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
theorem s3_n_2 : 4 = s3_d_2.length := rfl
def s3_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_3 : LevelN true s3_T 3 s3_d_3 := levelStep_fast (nl := 4) (nx := s3_x_2) (decHints s3_P 4 [531]) s3_cfg s3_l_2 s3_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T : Nat := 13599952493558414524
def s4_R : List Nat := [0,1,2]
def s4_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
def s4_Z : List SliceD := []
theorem s4_Z_ok : ∀ s ∈ s4_Z, SliceProp true s4_R s4_T s := fun _ h => by cases h
def s4_C : List (Nat × List (Nat × Nat × Nat)) := []
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[2,3,4,5,7],[0,1,6])
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [4,8,16,32,128]
def s4_QM : List Nat := [1,2,64]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 0 0 7 5 3 8 4681 32767 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
def s4_P : List (List Nat) := [[0,1,2,3]]
def s4_d_1:=[[w227,w1],[w230,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_1 : LevelN true s4_T 1 s4_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 0) rfl rfl (by decide +kernel)
def s4_x_1 := toC16 s4_d_1
theorem s4_n_1 : 2 = s4_d_1.length := rfl
def s4_d_2:=[[w26,w0,w1],[w63,w0,w1],[w49,w0,w1],[w50,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_2 : LevelN true s4_T 2 s4_d_2 := levelStep_fast (nl := 2) (nx := s4_x_1) (decHints s4_P 2 [1]) s4_cfg s4_l_1 s4_n_1 rfl (by decide +kernel)
def s4_x_2 := toC16 s4_d_2
theorem s4_n_2 : 4 = s4_d_2.length := rfl
def s4_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 4) (nx := s4_x_2) (decHints s4_P 4 [0x1302]) s4_cfg s4_l_2 s4_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T : Nat := 434041037028460038
def s5_R : List Nat := [0,1,2]
def s5_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
def s5_Z : List SliceD := []
theorem s5_Z_ok : ∀ s ∈ s5_Z, SliceProp true s5_R s5_T s := fun _ h => by cases h
def s5_C : List (Nat × List (Nat × Nat × Nat)) := []
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[1,2],[0,3,4,5,6,7])
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [2,4]
def s5_QM : List Nat := [1,8,16,32,64,128]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 0 0 63 2 6 64 65 4095 s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
def s5_P : List (List Nat) := [[0,1,2,3]]
def s5_d_1:=[[w69,w86],[w75,w9]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_1 : LevelN true s5_T 1 s5_d_1 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 0 []) s5_cfg (LevelN_nil true s5_T 0) rfl rfl (by decide +kernel)
def s5_x_1 := toC16 s5_d_1
theorem s5_n_1 : 2 = s5_d_1.length := rfl
def s5_d_2:=[[w69,w0,w1],[w86,w2,w1],[w2,w1,w9],[w0,w1,w75]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_2 : LevelN true s5_T 2 s5_d_2 := levelStep_fast (nl := 2) (nx := s5_x_1) (decHints s5_P 4 [0x1100]) s5_cfg s5_l_1 s5_n_1 rfl (by decide +kernel)
def s5_x_2 := toC16 s5_d_2
theorem s5_n_2 : 4 = s5_d_2.length := rfl
def s5_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_3 : LevelN true s5_T 3 s5_d_3 := levelStep_fast (nl := 4) (nx := s5_x_2) (decHints s5_P 4 [0x1203]) s5_cfg s5_l_2 s5_n_2 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T : Nat := 10272304543006887566
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
def s6_Z : List SliceD := []
theorem s6_Z_ok : ∀ s ∈ s6_Z, SliceProp true s6_R s6_T s := fun _ h => by cases h
def s6_C : List (Nat × List (Nat × Nat × Nat)) := []
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,7],[0,4,5,6])
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,128]
def s6_QM : List Nat := [1,16,32,64]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 0 0 15 4 4 16 4369 65535 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
def s6_P : List (List Nat) := []
def s6_d_3:=[[w2,w0,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 0 []) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 461063047115834982
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s7_B s5_B s5_L (by decide +kernel)
def s7_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s7_Z_ok : ∀ s ∈ s7_Z, SliceProp true s7_R s7_T s := by
  intro s hs
  unfold s7_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s7_s_0
  exact absurd hs (by simp)
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,2,5,6,9,10],[0,3,4,7,8,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,4,32,64,512,1024]
def s7_QM : List Nat := [1,8,16,128,256,2048,4096,8192,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
def s7_P : List (List Nat) := [[0]]
def s7_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 2 [736]) s7_cfg (LevelN_nil true s7_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 5 := lowSearch s7_B s7_l_4 (by decide +kernel)

def s8_T : Nat := 772942080207620794
def s8_R : List Nat := [0,1,2,3]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
def s8_Z : List SliceD := []
theorem s8_Z_ok : ∀ s ∈ s8_Z, SliceProp true s8_R s8_T s := fun _ h => by cases h
def s8_C : List (Nat × List (Nat × Nat × Nat)) := []
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4,5,7,9,11],[0,2,6,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,8,16,32,128,512,2048]
def s8_QM : List Nat := [1,4,64,256,1024,4096,8192,16384,32768]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
def s8_P : List (List Nat) := []
def s8_d_3:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_3 : LevelN true s8_T 3 s8_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 0 []) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T : Nat := 53481061631262910
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s9_B s5_B s5_L (by decide +kernel)
def s9_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s9_Z_ok : ∀ s ∈ s9_Z, SliceProp true s9_R s9_T s := by
  intro s hs
  unfold s9_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s9_s_0
  exact absurd hs (by simp)
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4,5,7],[0,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [2,4,8,16,32,128]
def s9_QM : List Nat := [1,64,256,512,1024,2048,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
def s9_P : List (List Nat) := [[0]]
def s9_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 2 [0x7e0]) s9_cfg (LevelN_nil true s9_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 5 := lowSearch s9_B s9_l_4 (by decide +kernel)

def s10_T : Nat := 12385087956713516
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s10_s_0 : SliceProp true s10_R s10_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s10_B s5_B s5_L (by decide +kernel)
def s10_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s10_Z_ok : ∀ s ∈ s10_Z, SliceProp true s10_R s10_T s := by
  intro s hs
  unfold s10_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s10_s_0
  exact absurd hs (by simp)
def s10_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[2,3,5],[0,1,4,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [4,8,32]
def s10_QM : List Nat := [1,2,16,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 1 1 8191 3 13 8192 67117057 549755813887 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
def s10_P : List (List Nat) := [[0]]
def s10_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_4 : LevelN true s10_T 4 s10_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 2 [0x7e0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 5 := lowSearch s10_B s10_l_4 (by decide +kernel)

def s11_T : Nat := 12608582498477846266
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s11_s_0 : SliceProp true s11_R s11_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s11_B s2_B s2_L (by decide +kernel)
def s11_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s11_Z_ok : ∀ s ∈ s11_Z, SliceProp true s11_R s11_T s := by
  intro s hs
  unfold s11_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s11_s_0
  exact absurd hs (by simp)
def s11_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,15],[0,2,8,12,14])
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,8,16,32,64,128,512,1024,2048,8192,32768]
def s11_QM : List Nat := [1,4,256,4096,16384]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
def s11_P : List (List Nat) := [[0]]
def s11_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_4 : LevelN true s11_T 4 s11_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 2 [0x7e0]) s11_cfg (LevelN_nil true s11_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 5 := lowSearch s11_B s11_l_4 (by decide +kernel)

def s12_T : Nat := 644024573749102832
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s12_s_0 : SliceProp true s12_R s12_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s12_B s2_B s2_L (by decide +kernel)
def s12_Z : List SliceD := [(12297829382473034410,4,[1,2,3],false)]
theorem s12_Z_ok : ∀ s ∈ s12_Z, SliceProp true s12_R s12_T s := by
  intro s hs
  unfold s12_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s12_s_0
  exact absurd hs (by simp)
def s12_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,11],[0,1,2,3,8,9,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [16,32,64,128,2048]
def s12_QM : List Nat := [1,2,4,8,256,512,1024,4096,8192,16384,32768]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
def s12_P : List (List Nat) := [[0]]
def s12_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_4 : LevelN true s12_T 4 s12_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 2 [0xae0]) s12_cfg (LevelN_nil true s12_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 5 := lowSearch s12_B s12_l_4 (by decide +kernel)

def s13_T : Nat := 7318461065330714
def s13_R : List Nat := [0,1,2,3]
def s13_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (3689348814741910323,4,[0,2,3],false) := mkSlice (w := 0) s13_B s5_B s5_L (by decide +kernel)
def s13_Z : List SliceD := [(3689348814741910323,4,[0,2,3],false)]
theorem s13_Z_ok : ∀ s ∈ s13_Z, SliceProp true s13_R s13_T s := by
  intro s hs
  unfold s13_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s13_s_0
  exact absurd hs (by simp)
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [2,8,16]
def s13_QM : List Nat := [1,4,32,64,128,256,512,1024,2048,4096,8192,16384,32768]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 1 1 8191 3 13 8192 67117057 549755813887 s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
def s13_P : List (List Nat) := [[0]]
def s13_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_4 : LevelN true s13_T 4 s13_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 2 [0x7e0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 5 := lowSearch s13_B s13_l_4 (by decide +kernel)

def s14_T : Nat := 164946853241684554
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (14757395258967641292,4,[0,2,3],false) := mkSlice (w := 2) s14_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_s_1 : SliceProp true s14_R s14_T (71777214294589695,4,[1,0,2],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
def s14_Z : List SliceD := [(14757395258967641292,4,[0,2,3],false),(71777214294589695,4,[1,0,2],false)]
theorem s14_Z_ok : ∀ s ∈ s14_Z, SliceProp true s14_R s14_T s := by
  intro s hs
  unfold s14_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s14_s_1
  exact absurd hs (by simp)
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[1,3,6,9],[0,2,4,5,7,8,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [2,8,64,512]
def s14_QM : List Nat := [1,4,16,32,128,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 2 2 4095 4 12 4096 68736258049 281474976710655 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
def s14_P : List (List Nat) := [[0,1,3,2,4,5,6]]
def s14_d_3:=[[w169,w2,w0,w1],[w69,w63,w0,w3],[w227,w2,w1,w3],[w2,w377,w1,w3],[w2,w0,w1,w126]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_3 : LevelN true s14_T 3 s14_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 0 []) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide +kernel)
def s14_x_3 := toC16 s14_d_3
theorem s14_n_3 : 5 = s14_d_3.length := rfl
def s14_d_4:=[[w69,w2,w0,w1,w3],[w63,w2,w0,w1,w3],[w50,w2,w0,w1,w3],[w2,w0,w1,w75,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 5) (nx := s14_x_3) (decHints s14_P 10 [0x3105164022]) s14_cfg s14_l_3 s14_n_3 rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
theorem s14_n_4 : 4 = s14_d_4.length := rfl
def s14_d_5:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_5 : LevelN true s14_T 5 s14_d_5 := levelStep_fast (nl := 4) (nx := s14_x_4) (decHints s14_P 12 [0x1e17e01e123541e0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T : Nat := 52918103087775932
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s15_s_0 : SliceProp true s15_R s15_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s15_B s5_B s5_L (by decide +kernel)
def s15_Z : List SliceD := [(6148914691236517205,4,[1,2,3],false)]
theorem s15_Z_ok : ∀ s ∈ s15_Z, SliceProp true s15_R s15_T s := by
  intro s hs
  unfold s15_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s15_s_0
  exact absurd hs (by simp)
def s15_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[2,3,4,5,7],[0,1,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [4,8,16,32,128]
def s15_QM : List Nat := [1,2,64,256,512,1024,2048,4096,8192,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
def s15_P : List (List Nat) := [[0]]
def s15_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_4 : LevelN true s15_T 4 s15_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 2 [0x7e0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T : Nat := 786453085251308266
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ s ∈ s16_Z, SliceProp true s16_R s16_T s := fun _ h => by cases h
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,8,32,64,128,512,2048]
def s16_QM : List Nat := [1,4,16,256,1024,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
def s16_P : List (List Nat) := []
def s16_d_3:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 9865848474609289450
def s17_R : List Nat := [0,1,2,3]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s17_B s6_B s6_L (by decide +kernel)
def s17_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false)]
theorem s17_Z_ok : ∀ s ∈ s17_Z, SliceProp true s17_R s17_T s := by
  intro s hs
  unfold s17_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s17_s_0
  exact absurd hs (by simp)
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,3,5,6,7,11,15],[0,2,4,8,9,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,8,32,64,128,2048,32768]
def s17_QM : List Nat := [1,4,16,256,512,1024,4096,8192,16384]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 1 1 511 7 9 512 18049651735527937 (ofL [1152921504606846975,7]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
def s17_P : List (List Nat) := [[0]]
def s17_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_4 : LevelN true s17_T 4 s17_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 2 [992]) s17_cfg (LevelN_nil true s17_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 5 := lowSearch s17_B s17_l_4 (by decide +kernel)

def s18_T : Nat := 10082587513851775980
def s18_R : List Nat := [0,1,2,3]
def s18_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s18_s_0 : SliceProp true s18_R s18_T (17361641481138401520,4,[0,1,3],false) := mkSlice (w := 4) s18_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_1 : SliceProp true s18_R s18_T (6148914691236517205,4,[1,2,3],false) := mkSlice (w := 0) s18_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_2 : SliceProp true s18_R s18_T (12297829382473034410,4,[1,2,3],false) := mkSlice (w := 1) s18_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_3 : SliceProp true s18_R s18_T (3689348814741910323,4,[0,3,2],false) := mkSlice (w := 0) s18_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_4 : SliceProp true s18_R s18_T (1085102592571150095,4,[0,1,3],false) := mkSlice (w := 0) s18_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_s_5 : SliceProp true s18_R s18_T (18374966859414961920,3,[2,1,0],true) := mkSlice (w := 8) s18_B s0_B s0_L (by decide +kernel)
def s18_Z : List SliceD := [(17361641481138401520,4,[0,1,3],false),(6148914691236517205,4,[1,2,3],false),(12297829382473034410,4,[1,2,3],false),(3689348814741910323,4,[0,3,2],false),(1085102592571150095,4,[0,1,3],false),(18374966859414961920,3,[2,1,0],true)]
theorem s18_Z_ok : ∀ s ∈ s18_Z, SliceProp true s18_R s18_T s := by
  intro s hs
  unfold s18_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s18_s_5
  exact absurd hs (by simp)
def s18_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(3,[]),(2,[]),(4,[]),(5,[]),(1,[(1,0,1)]),(2,[(1,0,1)]),(1,[(3,0,1)]),(2,[(3,0,1)]),(2,[(3,0,2)]),(3,[(1,0,1)]),(3,[(2,0,1)]),(3,[(0,0,2)]),(3,[(3,0,2)]),(1,[(0,1,2)]),(4,[(0,0,2)]),(4,[(0,0,1)]),(2,[(1,0,2)]),(1,[(3,1,2)]),(2,[(1,0,1),(3,0,2)]),(4,[(3,0,2)]),(4,[(3,0,1)]),(3,[(1,0,1),(0,2,3)]),(1,[(0,1,2),(1,0,3)]),(1,[(3,0,1),(3,3,2)]),(2,[(1,0,2),(3,0,1)]),(4,[(0,0,1),(3,3,2)]),(3,[(3,0,2),(1,1,3)])]
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,6,7,8,9,11,15],[0,1,4,10,12,13,14])
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [4,8,32,64,128,256,512,2048,32768]
def s18_QM : List Nat := [1,2,16,1024,4096,8192,16384]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 29 29 127 9 7 128 72624976668147841 (ofL [1152921504606846975,7]) s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
def s18_P : List (List Nat) := [[0,1,2,4,3,5,6,7,8,9,10,11,12,13,14,15],[16,17,23,18,33,19,20,21,29,30,119,32,34,35,36,38],[44,113,31,41,48,50,51,54,99,124,22,39,43,45,46,49],[52,55,56,59,60,65,83,91,98,102,118,125,128,130,131,37],[40,47,53,72,73,77,81,82,90,94,97,101,104,105,109,111],[123,153,173,174,190,223,42,57,58,64,67,68,70,79,87,88],[89,93,95,96,106,107,108,114,115,122,126,129,138,142,144,156],[171,254,62,66,69,71,74,78,80,84,86,92,100,103,110,116],[117,120,121,127,133,141,163,188,189,194,216,217,218,220,221,222],[227,252,364,380,390,420,61,63,75,76,85,112,132,134,137,139],[140,145,146,149,152,154,158,159,160,161,162,164,165,168,172,175],[178,179,181,182,185,186,187,191,195,197,199,200,202,205,206,207],[210,215,219,229,233,234,244,301,372,25,26,135,136,143,147,148],[150,151,157,166,167,169,170,176,177,180,183,184,192,196,198,201],[203,208,209,211,212,213,214,228,230,235,236,237,238,240,241,243],[245,246,247,250,251,253,255,263,264,266,273,293,294,306,333,335],[359,371,373,425,430,444,24,27,155,193,204]]
def s18_d_2:=[[w11,w338,w0],[w37,w83],[w37,w83,w3],[w24,w83,w3],[w24,w9,w66],[w34,w161,w52],[w199,w0,w52]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 2 [0xebb]) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
theorem s18_n_2 : 7 = s18_d_2.length := rfl
def s18_d_3:=[[w112,w6,w2,w9],[w56,w2,w36,w71],[w94,w2,w0,w43],[w277,w2,w0,w3],[w279,w187,w0,w3],[w171,w24,w0,w3],[w219,w18,w2,w0],[w40,w18,w9,w7],[w11,w6,w145,w0],[w11,w59,w3,w7],[w11,w181,w2,w3],[w11,w145,w0,w7],[w11,w184,w0,w3],[w11,w24,w0,w43],[w11,w24,w0,w66],[w11,w24,w9,w3],[w11,w2,w43,w45],[w11,w2,w79,w7],[w11,w2,w45,w66],[w11,w2,w52,w7],[w11,w2,w252,w3],[w11,w35,w9,w3],[w11,w35,w3,w7],[w174,w2,w9,w3],[w113,w2,w45,w3],[w6,w18,w89,w1],[w6,w34,w0,w52],[w6,w2,w193,w1],[w6,w2,w0,w133],[w6,w2,w0,w108],[w6,w2,w83,w3],[w6,w2,w9,w66],[w6,w197,w0,w3],[w6,w35,w83,w3],[w176,w59,w9,w3],[w176,w2,w9,w3],[w144,w2,w72,w3],[w115,w342,w1,w3],[w115,w24,w1,w3],[w115,w35,w1,w3],[w115,w373,w1,w3],[w26,w50,w71,w3],[w59,w51,w9,w3],[w18,w51,w9,w3],[w184,w0,w9,w3],[w185,w34,w0,w52],[w334,w187,w0,w3],[w336,w0,w9,w3],[w186,w2,w9,w3],[w37,w231,w0,w1],[w37,w2,w1,w72],[w37,w0,w107],[w37,w0,w107,w3],[w37,w0,w1,w136],[w231,w0,w1,w3],[w232,w0,w1,w3],[w232,w0,w9,w3],[w49,w83,w3],[w24,w196,w0,w3],[w24,w0,w43,w1],[w24,w0,w1,w66],[w24,w1,w72,w3],[w24,w9,w3,w7],[w349,w0,w1,w3],[w351,w0,w1,w3],[w34,w195,w0,w3],[w34,w0,w43,w3],[w34,w0,w52,w166],[w34,w0,w52,w7],[w34,w0,w108,w3],[w34,w0,w72,w3],[w34,w0,w83,w3],[w34,w81,w9,w3],[w34,w161,w9,w3],[w12,w0,w108,w3],[w12,w0,w83,w3],[w190,w0,w43,w3],[w102,w0,w43,w3],[w102,w0,w72,w3],[w2,w375,w0,w3],[w2,w36,w83,w3],[w2,w0,w43,w164],[w2,w0,w43,w258],[w2,w0,w391,w3],[w2,w0,w392,w3],[w2,w0,w133,w7],[w2,w0,w394,w3],[w2,w0,w52,w126],[w2,w0,w52,w166],[w2,w0,w431,w3],[w2,w0,w432,w3],[w2,w0,w108,w7],[w2,w96,w71,w3],[w2,w120,w72,w3],[w2,w71,w89,w3],[w2,w71,w79,w1],[w2,w81,w121,w3],[w2,w161,w9,w3],[w197,w0,w9,w3],[w197,w0,w3],[w366,w0,w1,w3],[w370,w0,w1,w3],[w199,w0,w1,w3],[w199,w0,w9,w3],[w35,w71,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_3 : LevelN true s18_T 3 s18_d_3 := levelStep_fast (nl := 7) (nx := s18_x_2) (decHints s18_P 50 [0xf8f9bdb9bdbbb0b2,0xbbbbcfbbe8f2c2b1,0x71c1b0ebb0c7bbb9,0x7b7bebccf7bbcf4b,0x7c0e7bfc9c10df7c,0xe7b1c0e79ba0caeb,0x2c70]) s18_cfg s18_l_2 s18_n_2 rfl (by decide +kernel)
def s18_x_3 := toC16 s18_d_3
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_3 : 105 = s18_d_3.length := by decide +kernel
def s18_d_4_0:=[[w28,w29,w18,w0,w1],[w28,w11,w18,w0,w3],[w28,w11,w2,w0,w43],[w28,w11,w2,w0,w66],[w28,w11,w2,w9,w3],[w28,w11,w198,w0,w3],[w28,w113,w2,w0,w3],[w28,w6,w18,w0,w1],[w28,w59,w0,w9,w3],[w28,w18,w0,w9,w3],[w28,w2,w0,w43,w1],[w28,w2,w0,w121,w3],[w28,w87,w0,w1,w3],[w268,w11,w2,w0,w3],[w58,w29,w6,w2,w1],[w58,w6,w24,w1,w3],[w58,w6,w12,w2,w1],[w58,w6,w35,w1,w3],[w58,w2,w156,w0,w1],[w58,w2,w120,w1,w3],[w58,w2,w106,w1,w3],[w112,w29,w2,w0,w1],[w112,w11,w2,w0,w3],[w112,w6,w2,w0,w1],[w112,w2,w0,w9,w3],[w56,w29,w18,w2,w0],[w56,w29,w2,w36,w0],[w56,w37,w2,w0,w1],[w56,w24,w0,w1,w3],[w56,w2,w0,w71,w3],[w56,w2,w0,w52,w3],[w56,w35,w0,w1,w3],[w169,w11,w2,w0,w3],[w94,w11,w2,w0,w3],[w94,w6,w2,w0,w1],[w94,w6,w2,w0,w9],[w94,w2,w0,w52,w3],[w94,w2,w0,w9,w7],[w142,w24,w0,w1,w3],[w142,w2,w157,w0,w3],[w142,w35,w0,w1,w3],[w276,w114,w2,w0,w3],[w278,w37,w2,w0,w1],[w69,w2,w0,w43,w3],[w69,w2,w0,w72,w3],[w282,w2,w0,w1,w3],[w171,w6,w2,w0,w3],[w171,w6,w35,w0,w3],[w86,w2,w51,w1,w3],[w86,w2,w81,w1,w3],[w285,w2,w0,w1,w3],[w287,w2,w0,w1,w3],[w29,w26,w50,w0,w3],[w29,w18,w50,w0,w3],[w29,w37,w2,w0,w1],[w29,w24,w0,w1,w3],[w29,w191,w0,w1,w3],[w29,w2,w0,w96,w3],[w29,w2,w0,w89,w3],[w29,w2,w0,w79,w1],[w29,w2,w0,w1,w110],[w29,w194,w0,w1,w3],[w29,w35,w0,w1,w3],[w288,w2,w0,w1,w110],[w172,w6,w2,w0,w3],[w172,w2,w36,w0,w3],[w290,w2,w0,w1,w3],[w291,w2,w0,w1,w3],[w219,w2,w0,w3],[w220,w24,w0,w1,w3],[w294,w2,w0,w1,w3],[w74,w35,w0,w1,w3],[w40,w11,w18,w0,w3],[w40,w11,w2,w9,w3],[w40,w11,w198,w0,w3],[w40,w6,w18,w0,w1],[w40,w59,w0,w9,w3],[w40,w18,w0,w1,w7],[w40,w18,w0,w9,w3],[w40,w2,w1,w72,w3],[w40,w2,w9,w3,w7],[w296,w2,w0,w1,w3],[w297,w2,w0,w1,w3],[w298,w2,w0,w1,w3],[w143,w24,w0,w1,w3],[w143,w2,w0,w162,w3],[w143,w35,w0,w1,w3],[w299,w114,w2,w0,w3],[w11,w174,w2,w0,w3],[w11,w223,w2,w0,w3],[w11,w6,w18,w2,w0],[w11,w6,w24,w0,w3],[w11,w6,w2,w0,w43],[w11,w6,w2,w0,w66],[w11,w6,w2,w0,w33],[w11,w6,w2,w9,w3],[w11,w6,w2,w3,w7],[w11,w6,w35,w0,w3],[w11,w114,w2,w0,w3],[w11,w144,w2,w0,w3],[w11,w59,w0,w3],[w11,w18,w2,w0,w7],[w11,w18,w2,w9,w3],[w11,w145,w0,w3],[w11,w145,w0,w3,w66],[w11,w147,w0,w3],[w11,w337,w2,w0,w3],[w11,w186,w2,w0,w3],[w11,w24,w0,w1,w3],[w11,w24,w0,w3],[w11,w153,w0,w30,w3],[w11,w153,w0,w3,w33],[w11,w34,w0,w3],[w11,w12,w2,w0,w43],[w11,w12,w2,w0,w66],[w11,w12,w2,w9,w3],[w11,w12,w0,w30,w3],[w11,w12,w0,w3,w33],[w11,w190,w0,w3],[w11,w190,w0,w3,w66],[w11,w102,w0,w3],[w11,w2,w367,w0,w3],[w11,w2,w242,w0,w3],[w11,w2,w0,w51,w3],[w11,w2,w0,w120,w3],[w11,w2,w0,w43,w7],[w11,w2,w0,w133,w3],[w11,w2,w0,w71,w3],[w11,w2,w0,w134,w3],[w11,w2,w0,w81,w3],[w11,w2,w0,w79,w3],[w11,w2,w0,w45,w3],[w11,w2,w0,w163,w3],[w11,w2,w0,w250,w3],[w11,w2,w0,w52,w3],[w11,w2,w0,w3,w164],[w11,w2,w0,w3,w165],[w11,w2,w0,w3,w258],[w11,w2,w0,w66,w7],[w11,w2,w0,w33,w7],[w11,w2,w45,w1,w3],[w11,w2,w45,w3],[w11,w2,w30,w9,w3],[w11,w2,w30,w3,w7],[w11,w2,w9,w3,w33],[w11,w2,w9,w3,w7],[w11,w35,w0,w1,w3],[w11,w35,w0,w3],[w174,w2,w0,w1,w3],[w113,w18,w2,w0,w3],[w113,w12,w2,w0,w3],[w113,w2,w0,w3,w33],[w300,w2,w0,w1,w3],[w301,w2,w0,w1,w3],[w302,w2,w0,w1,w3],[w6,w115,w2,w1,w3],[w6,w59,w0,w1,w3],[w6,w59,w0,w9,w3],[w6,w18,w24,w0,w1],[w6,w18,w50,w0,w1],[w6,w18,w2,w0,w9],[w6,w18,w2,w1,w7],[w6,w147,w0,w1,w3],[w6,w148,w2,w0,w1],[w6,w37,w24,w0,w1],[w6,w24,w0,w1,w3],[w6,w24,w0,w1,w33],[w6,w24,w0,w9,w3],[w6,w24,w1,w3,w7],[w6,w348,w0,w1,w3],[w6,w34,w0,w1,w3],[w6,w34,w0,w9,w3],[w6,w353,w0,w1,w3],[w6,w102,w0,w1,w3],[w6,w2,w196,w0,w3],[w6,w2,w243,w0,w1],[w6,w2,w0,w43,w1],[w6,w2,w0,w134,w1],[w6,w2,w0,w79,w1],[w6,w2,w0,w107,w3],[w6,w2,w0,w1,w163],[w6,w2,w0,w1,w52],[w6,w2,w0,w1,w164],[w6,w2,w0,w1,w165],[w6,w2,w0,w1,w66],[w6,w2,w0,w1,w126],[w6,w2,w0,w52,w9],[w6,w2,w0,w9,w33],[w6,w2,w71,w1,w3],[w6,w2,w81,w1,w3],[w6,w2,w89,w1,w3],[w6,w2,w45,w1,w3],[w6,w2,w30,w9,w3],[w6,w2,w1,w72,w3],[w6,w2,w9,w3,w7],[w6,w362,w0,w1,w3],[w6,w196,w35,w0,w3],[w6,w368,w0,w1,w3],[w6,w35,w0,w1,w3],[w6,w35,w0,w9,w3],[w6,w35,w1,w3,w7],[w304,w2,w0,w1,w3],[w176,w2,w0,w1,w3],[w306,w2,w0,w1,w3],[w114,w12,w0,w1,w3],[w114,w2,w0,w9,w3],[w144,w2,w0,w38,w3],[w309,w2,w0,w1,w3],[w115,w2,w1,w3],[w311,w2,w0,w1,w3],[w313,w2,w0,w1,w3],[w178,w18,w2,w0,w1],[w178,w2,w0,w1,w33],[w314,w2,w0,w1,w3],[w26,w2,w96,w1,w3],[w26,w2,w71,w1,w3],[w26,w0,w1,w3,w126],[w319,w0,w96,w1,w3],[w320,w0,w1,w3],[w321,w2,w0,w1,w3],[w323,w2,w0,w1,w3],[w63,w37,w0,w1],[w63,w37,w0,w1,w3],[w63,w12,w0,w9,w3],[w324,w2,w0,w1,w3],[w59,w34,w0,w3],[w59,w12,w0,w9,w3],[w59,w195,w0,w9,w3],[w59,w0,w106,w9,w3],[w59,w0,w1,w3,w7],[w59,w0,w9,w3,w256],[w59,w0,w9,w3,w7],[w181,w2,w0,w1,w3],[w181,w2,w0,w9,w3],[w18,w50,w0,w1,w7],[w18,w50,w0,w9,w3],[w18,w34,w0,w9,w3],[w18,w2,w0,w38,w61],[w18,w2,w0,w204,w3],[w18,w2,w0,w1,w206],[w18,w2,w0,w1,w253],[w18,w2,w0,w1,w259],[w18,w2,w0,w205,w3],[w18,w2,w0,w121,w3],[w18,w2,w0,w9,w7],[w18,w0,w51,w1,w3],[w18,w0,w89,w1,w3],[w147,w36,w0,w1,w3],[w184,w0,w1,w3],[w328,w2,w0,w1,w3],[w329,w2,w0,w1,w3],[w185,w34,w0,w9,w3],[w185,w2,w0,w9,w3],[w330,w2,w0,w1,w3],[w148,w2,w0,w1,w7],[w148,w2,w0,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_0 : LevelN true s18_T 4 s18_d_4_0 := levelStep_fast (nl := 105) (nx := s18_x_3) (decHints s18_P 529 [0xb15b35d33e8f38c5,0x431b80f90f3ba3f1,0x2234013402f7df1f,0x1eb352cdb1b62db4,0x7c3203ebd2f74fa,0x94f03fb2f04f2e02,0x2e2f34f6cab1a793,0x1a1512f0761c1c42,0xb51f05abd2f74fab,0xcab40b94f54ec50a,0x462f2c50cd2f2006,0xb6210b3b300b62f0,0x103c7433c20b3c0,0x4fb2f42fd0f03f,0xd0b1f392205d6b97,0xcac9d08c1f40f1d9,0x690903bc802bc35,0xb3a0ff8f23b4c990,0xf300840f50f997c,0xf1d65c5c42f52f9a,0x6b0078cb32b688b1,0x960f32d5b38872f,0x5b65b8c0b5b1b20d,0x92f5b00921f8821f,0x702308620824d388,0xf36c34f9c324d3d8,0xbc2f0250f941f206,0x306882d60f1e0220,0x99ac39c4c083df8f,0xc3270f5d20bbc7ac,0x4e3ff1f02f214146,0x22cc2b11b13b7f5f,0xcd741ba114bd7dbb,0x6f2b06b130f1411b,0xb120f146d2b06b61,0x3042fa8da32f4505,0x2f1010208da4b400,0x1f20b626d0319da5,0xbb660cc3110094fd,0xf32f1420cd0d0fdb,0x1440bb5f6114a73,0x370b5b0b34e1fa41,0x4283f93f034ad0c0,0xfc20f12f01303310,0xac3f2041b1b7fc14,0x1ac0fbd3b3b11a3b,0x96e0f67e0f7760e0,0xd6004cc5f3b74c6,0xc4b72b01f42b0d60,0xf1b1b3c2200f022,0x90fcb0cccb2b2b58,0xf0b3f6072bed018c,0xf2f62f2]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4_1:=[[w331,w2,w0,w1,w3],[w333,w37,w2,w0,w1],[w335,w2,w0,w1,w3],[w186,w2,w0,w1,w3],[w37,w341,w2,w0,w1],[w37,w2,w0,w38,w1],[w37,w2,w0,w1,w427],[w37,w2,w0,w1,w61],[w37,w0,w1,w3,w33],[w37,w0,w1,w33],[w187,w0,w1,w3],[w339,w2,w0,w1,w3],[w49,w2,w1,w72,w3],[w49,w0,w107,w3],[w49,w0,w1,w3,w136],[w343,w0,w96,w1,w3],[w24,w35,w0,w1,w3],[w24,w157,w0,w1,w3],[w24,w0,w38,w1,w3],[w24,w0,w1,w162,w3],[w24,w0,w1,w9,w3],[w24,w0,w1,w3,w7],[w24,w0,w1,w3,w61],[w24,w0,w9,w3],[w346,w2,w0,w1,w3],[w153,w2,w0,w43,w3],[w350,w2,w0,w1,w3],[w50,w2,w0,w71,w3],[w50,w2,w0,w52,w3],[w50,w87,w0,w1,w3],[w352,w2,w0,w1,w3],[w34,w2,w0,w52,w3],[w34,w0,w89,w9,w3],[w34,w0,w30,w9,w3],[w34,w0,w38,w3],[w34,w0,w1,w3,w7],[w34,w0,w52,w3],[w34,w0,w9,w3,w166],[w34,w0,w9,w3,w33],[w34,w0,w9,w3,w7],[w234,w2,w0,w1,w3],[w234,w2,w0,w9,w3],[w12,w2,w0,w43,w1],[w12,w2,w0,w204,w3],[w12,w2,w0,w1,w66],[w12,w2,w0,w205,w3],[w12,w2,w0,w121,w3],[w12,w0,w106,w1,w3],[w12,w0,w30,w9,w3],[w12,w0,w107,w3],[w12,w0,w9,w3,w33],[w191,w0,w38,w1,w3],[w102,w36,w0,w1,w3],[w102,w0,w38,w3],[w2,w193,w0,w1,w3],[w2,w193,w0,w1,w7],[w2,w359,w0,w1,w3],[w2,w195,w0,w9,w3],[w2,w363,w0,w1,w3],[w2,w156,w36,w0,w1],[w2,w156,w0,w9,w3],[w2,w364,w0,w1,w3],[w2,w365,w0,w1,w3],[w2,w242,w0,w1,w3],[w2,w371,w0,w1,w3],[w2,w105,w45,w1,w3],[w2,w374,w0,w1,w3],[w2,w378,w0,w1,w3],[w2,w36,w0,w107,w3],[w2,w36,w0,w1,w136],[w2,w36,w71,w1,w3],[w2,w36,w81,w1,w3],[w2,w36,w89,w1,w3],[w2,w36,w45,w1,w3],[w2,w36,w38,w1,w7],[w2,w36,w1,w72,w3],[w2,w243,w0,w1,w3],[w2,w0,w51,w9,w3],[w2,w0,w384,w1,w3],[w2,w0,w96,w9,w3],[w2,w0,w385,w1,w3],[w2,w0,w388,w1,w3],[w2,w0,w389,w1,w3],[w2,w0,w390,w1,w3],[w2,w0,w120,w38,w3],[w2,w0,w43,w1,w7],[w2,w0,w43,w9,w3],[w2,w0,w43,w3,w66],[w2,w0,w43,w3,w61],[w2,w0,w133,w1,w3],[w2,w0,w133,w3],[w2,w0,w393,w3],[w2,w0,w395,w1,w3],[w2,w0,w396,w1,w3],[w2,w0,w397,w1,w3],[w2,w0,w106,w9,w3],[w2,w0,w134,w1,w7],[w2,w0,w134,w9,w3],[w2,w0,w81,w9,w3],[w2,w0,w399,w1,w3],[w2,w0,w161,w1,w3],[w2,w0,w401,w1,w3],[w2,w0,w402,w1,w3],[w2,w0,w404,w1,w3],[w2,w0,w405,w1,w3],[w2,w0,w89,w9,w3],[w2,w0,w79,w1,w7],[w2,w0,w79,w1,w61],[w2,w0,w79,w9,w3],[w2,w0,w407,w1,w3],[w2,w0,w45,w9,w3],[w2,w0,w411,w1,w3],[w2,w0,w417,w1,w3],[w2,w0,w38,w1,w110],[w2,w0,w418,w1,w110],[w2,w0,w419,w1,w3],[w2,w0,w421,w1,w3],[w2,w0,w1,w422,w3],[w2,w0,w1,w206,w33],[w2,w0,w1,w423,w3],[w2,w0,w1,w424,w3],[w2,w0,w1,w163,w7],[w2,w0,w1,w426,w3],[w2,w0,w1,w428,w3],[w2,w0,w1,w429,w3],[w2,w0,w1,w430,w3],[w2,w0,w1,w52,w7],[w2,w0,w1,w251,w3],[w2,w0,w1,w108,w3],[w2,w0,w1,w433,w3],[w2,w0,w1,w252,w3],[w2,w0,w52,w9,w7],[w2,w0,w251,w9,w3],[w2,w0,w108,w9,w3],[w2,w0,w108,w3],[w2,w0,w72,w9,w3],[w2,w0,w72,w3,w61],[w2,w0,w83,w3],[w2,w0,w121,w3,w33],[w2,w0,w9,w3,w165],[w2,w0,w9,w3,w66],[w2,w0,w9,w3,w136],[w2,w0,w9,w3,w256],[w2,w0,w9,w3,w126],[w2,w0,w9,w3,w166],[w2,w0,w9,w33,w7],[w2,w51,w1,w9,w3],[w2,w51,w9,w3],[w2,w96,w30,w1,w3],[w2,w120,w1,w3,w7],[w2,w71,w30,w1,w3],[w2,w106,w1,w3,w7],[w2,w81,w1,w9,w3],[w2,w81,w9,w3],[w194,w0,w38,w1,w3],[w35,w157,w0,w1,w3],[w35,w0,w38,w1,w3],[w35,w0,w1,w162,w3],[w35,w0,w1,w9,w3],[w35,w0,w1,w3,w7],[w35,w0,w1,w3,w61],[w35,w0,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_4_1 : LevelN true s18_T 4 s18_d_4_1 := levelStep_fast (nl := 105) (nx := s18_x_3) (decHints s18_P 375 [0x1a0f24a14b222f1a,0xf1a1a1222f4b1a0a,0xaccf0ba0b0b0e1b0,0x1e0b119bd5faad3f,0xf2e4b446b22f3110,0x6b6bf3f6b7bd3fb0,0xc32fa6b66b4bdc0f,0xd1cd5cfc11bd0f11,0x1bcd5c866e5f0e6b,0xf51f11e8f41f9101,0xf702020f444ffb12,0x4b4b74b727876754,0xf82f7dd06b006bdc,0x82f006df0f6bdcb3,0x70e0dcf0f0dd0dd,0xb1b25b3b45b34732,0x24f90f5b11f447b4,0x7d2005ba2f4b55b0,0x2144ab4e0f007d2,0xb03431f3fb44b182,0x161b61370f3100fe,0xf3e2f22024137604,0x3292f3021f7c2072,0x400c1fc2f009920,0x37060e0f2f07361e,0xfc04030440843d,0xcf0f4d040e09c211,0xf7dd77b7dd032609,0x2f3dcd1f64f33724,0x14f77f3f7b70cada,0x20fb8d31f33711f7,0x7e1f07209d760fd,0xb754f0fb44f0e1f2,0xe6a3f61b613264f0,0x3448bec0013380f0,0xfbcac46b33701f4,0xac97710f84f742]) s18_cfg s18_l_3 s18_n_3 rfl (by decide +kernel)
def s18_d_4 : List (List Nat) := (s18_d_4_0 ++ s18_d_4_1)
theorem s18_l_4 : LevelN true s18_T 4 s18_d_4 := (LevelN_append s18_l_4_0 s18_l_4_1)
def s18_x_4 := toC16 s18_d_4
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_4 : 418 = s18_d_4.length := by decide +kernel
def s18_d_5:=[[w28,w86,w2,w0,w1,w3],[w28,w29,w2,w0,w1,w3],[w28,w11,w2,w0,w1,w3],[w28,w11,w2,w0,w3],[w28,w6,w2,w0,w1,w3],[w28,w26,w0,w1,w3],[w28,w18,w0,w1,w3],[w28,w2,w105,w0,w1,w3],[w28,w2,w36,w0,w1,w3],[w28,w2,w0,w38,w1,w3],[w28,w2,w0,w1,w9,w3],[w28,w2,w0,w9,w3],[w58,w69,w2,w0,w1,w3],[w58,w29,w2,w0,w1,w3],[w58,w6,w2,w1,w3],[w58,w63,w2,w0,w1,w3],[w58,w18,w2,w0,w1,w3],[w58,w50,w2,w0,w1,w3],[w58,w12,w2,w0,w1,w3],[w58,w2,w0,w38,w1,w3],[w58,w2,w0,w1,w75,w3],[w112,w2,w0,w1,w3],[w56,w29,w2,w0,w3],[w56,w40,w2,w0,w1,w3],[w56,w6,w2,w0,w1,w3],[w56,w26,w2,w0,w1,w3],[w56,w18,w2,w0,w1,w3],[w56,w49,w2,w0,w1,w3],[w56,w12,w2,w0,w1,w3],[w56,w2,w36,w0,w1,w3],[w56,w2,w0,w30,w1,w3],[w56,w2,w0,w9,w3],[w169,w2,w0,w1,w3],[w94,w2,w0,w1,w3],[w94,w2,w0,w9,w3],[w142,w6,w2,w0,w1,w3],[w69,w11,w2,w0,w3],[w69,w6,w2,w0,w1,w3],[w69,w2,w36,w0,w1,w3],[w69,w2,w0,w38,w3],[w69,w2,w0,w1,w3,w7],[w86,w18,w2,w0,w1,w3],[w86,w12,w2,w0,w1,w3],[w86,w2,w0,w1,w3,w33],[w29,w40,w2,w0,w1,w3],[w29,w11,w2,w0,w3],[w29,w6,w2,w0,w1,w3],[w29,w26,w2,w0,w1,w3],[w29,w18,w2,w0,w1,w3],[w29,w49,w2,w0,w1,w3],[w29,w50,w2,w0,w3],[w29,w12,w2,w0,w1,w3],[w29,w2,w36,w0,w1,w3],[w29,w2,w0,w30,w1,w3],[w29,w2,w0,w1,w3,w33],[w29,w2,w0,w1,w3,w7],[w172,w2,w0,w3],[w289,w2,w0,w1,w3,w7],[w220,w6,w2,w0,w1,w3],[w74,w6,w2,w0,w1,w3],[w40,w11,w2,w0,w1,w3],[w40,w11,w2,w0,w3],[w40,w6,w2,w0,w1,w3],[w40,w18,w0,w1,w3],[w40,w2,w0,w38,w1,w3],[w40,w2,w0,w1,w9,w3],[w40,w2,w0,w1,w3,w7],[w40,w2,w0,w1,w3,w61],[w40,w2,w0,w9,w3],[w143,w6,w2,w0,w1,w3],[w11,w6,w2,w0,w1,w3],[w11,w6,w2,w0,w3],[w11,w18,w2,w0,w1,w3],[w11,w18,w2,w0,w3],[w11,w153,w2,w0,w3],[w11,w12,w2,w0,w1,w3],[w11,w12,w2,w0,w3],[w11,w2,w198,w0,w3],[w11,w2,w0,w43,w3],[w11,w2,w0,w30,w1,w3],[w11,w2,w0,w30,w3],[w11,w2,w0,w1,w3,w33],[w11,w2,w0,w1,w3,w7],[w11,w2,w0,w75,w3],[w11,w2,w0,w9,w3],[w11,w2,w0,w3],[w11,w2,w0,w3,w66],[w11,w2,w0,w3,w33],[w11,w2,w0,w3,w7],[w11,w2,w0,w3,w61],[w11,w2,w9,w3],[w113,w2,w0,w3],[w223,w2,w0,w1,w3],[w6,w63,w2,w0,w1,w3],[w6,w18,w2,w0,w1],[w6,w18,w2,w0,w1,w3],[w6,w24,w2,w0,w1,w3],[w6,w24,w0,w1,w3],[w6,w50,w2,w0,w1,w3],[w6,w12,w2,w0,w1,w3],[w6,w2,w35,w0,w1,w3],[w6,w2,w157,w0,w1,w3],[w6,w2,w0,w30,w1,w3],[w6,w2,w0,w38,w1,w3],[w6,w2,w0,w1,w162,w3],[w6,w2,w0,w1,w75,w3],[w6,w2,w0,w1,w9,w3],[w6,w2,w0,w1,w3],[w6,w2,w0,w1,w3,w33],[w6,w2,w0,w1,w3,w7],[w6,w2,w0,w1,w3,w61],[w6,w2,w0,w1,w33],[w6,w2,w0,w9,w3],[w6,w2,w1,w3,w7],[w6,w35,w0,w1,w3],[w114,w2,w0,w1,w3],[w144,w2,w0,w1,w3],[w178,w2,w0,w1,w3],[w26,w50,w0,w1,w3],[w26,w2,w0,w38,w1,w3],[w26,w2,w0,w1,w3,w61],[w63,w49,w0,w1,w3],[w63,w12,w0,w1,w3],[w63,w2,w36,w0,w1,w3],[w63,w2,w0,w1,w3,w7],[w63,w2,w0,w9,w3],[w59,w2,w0,w9,w3],[w59,w0,w1,w3],[w59,w0,w9,w3],[w18,w50,w0,w1,w3],[w18,w2,w105,w0,w1,w3],[w18,w2,w36,w0,w1,w3],[w18,w2,w0,w38,w1,w3],[w18,w2,w0,w1,w9,w3],[w18,w2,w0,w1,w3,w7],[w18,w2,w0,w1,w3,w61],[w18,w2,w0,w1,w7],[w18,w2,w0,w9,w3],[w182,w2,w0,w1,w3,w7],[w147,w0,w1,w3],[w148,w2,w0,w1,w3],[w230,w2,w0,w3],[w37,w2,w0,w1],[w37,w2,w0,w1,w3],[w49,w2,w0,w38,w1,w3],[w49,w2,w0,w1,w3,w61],[w49,w0,w1,w3,w33],[w24,w0,w1,w3],[w50,w2,w36,w0,w1,w3],[w50,w2,w0,w1,w3,w7],[w50,w2,w0,w9,w3],[w34,w2,w0,w9,w3],[w34,w0,w1,w3],[w34,w0,w9,w3],[w12,w2,w105,w0,w1,w3],[w12,w2,w36,w0,w1,w3],[w12,w2,w0,w38,w1,w3],[w12,w2,w0,w1,w9,w3],[w12,w2,w0,w1,w3,w7],[w12,w2,w0,w1,w3,w61],[w12,w2,w0,w9,w3],[w12,w0,w30,w1,w3],[w12,w0,w1,w3,w33],[w191,w0,w1,w3],[w17,w2,w0,w1,w3,w7],[w102,w0,w1,w3],[w2,w156,w0,w1,w3],[w2,w241,w0,w3],[w2,w87,w0,w1,w3],[w2,w105,w0,w1,w3,w33],[w2,w36,w0,w38,w1,w3],[w2,w36,w0,w1,w75,w3],[w2,w36,w0,w1,w3,w33],[w2,w36,w0,w1,w3,w61],[w2,w36,w1,w3,w7],[w2,w0,w51,w1,w3],[w2,w0,w96,w1,w3],[w2,w0,w120,w1,w3],[w2,w0,w43,w1,w3],[w2,w0,w71,w1,w3],[w2,w0,w106,w1,w3],[w2,w0,w134,w1,w3],[w2,w0,w81,w1,w3],[w2,w0,w89,w1,w3],[w2,w0,w79,w1,w3],[w2,w0,w45,w1,w3],[w2,w0,w30,w38,w1,w3],[w2,w0,w30,w1,w9,w3],[w2,w0,w30,w1,w3,w7],[w2,w0,w30,w1,w3,w61],[w2,w0,w30,w9,w3],[w2,w0,w38,w1,w3,w33],[w2,w0,w38,w1,w3,w7],[w2,w0,w38,w9,w3],[w2,w0,w38,w3,w61],[w2,w0,w204,w3],[w2,w0,w107,w3],[w2,w0,w420,w1,w3,w7],[w2,w0,w1,w206,w3],[w2,w0,w1,w163,w3],[w2,w0,w1,w250,w3],[w2,w0,w1,w75,w3,w7],[w2,w0,w1,w52,w3],[w2,w0,w1,w72,w3],[w2,w0,w1,w9,w3,w33],[w2,w0,w1,w9,w3,w7],[w2,w0,w1,w3,w164],[w2,w0,w1,w3,w253],[w2,w0,w1,w3,w165],[w2,w0,w1,w3,w66],[w2,w0,w1,w3,w255],[w2,w0,w1,w3,w136],[w2,w0,w1,w3,w110],[w2,w0,w1,w3,w126],[w2,w0,w1,w3,w259],[w2,w0,w1,w3,w7],[w2,w0,w1,w110],[w2,w0,w1,w33,w7],[w2,w0,w205,w3],[w2,w0,w425,w3],[w2,w0,w249,w3],[w2,w0,w52,w9,w3],[w2,w0,w121,w3],[w2,w0,w9,w3],[w2,w0,w9,w3,w33],[w2,w0,w9,w3,w7],[w194,w0,w1,w3],[w35,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_5 : LevelN true s18_T 5 s18_d_5 := levelStep_fast (nl := 418) (nx := s18_x_4) (decHints s18_P 3277 [0x372f62a0f0122f0,0xd514300331d9f1db,0x896f2883854f39b0,0x1b87c0c69b81c982,0x4153c14afafeb0e8,0xe41141fc111b7bf,0x1df511df411b1b8c,0xb4c111b441cb1121,0x821f51df1db53c5e,0x91df2c50f41961df,0x130032fa1df030,0x1df62669b41c91df,0xdf00622660b1dfa6,0xc0e640f61b6761a1,0x9c301402b3f09b84,0x251d30f5fd0f82f2,0x225c3d52e20bf0af,0x301442abf21d552d,0xdf14611df60f524d,0xb31df18bb01dff01,0x1df14351df301412,0xdf7b1df2d841dfa4,0x2301430191df051,0x112150e241991df0,0xf0e4541b4430032,0xb3f0f03ac55d5bc7,0xcc5300d1f003f3fa,0x9d1bf141334f156d,0xf41238f0df203c1f,0xf1cc41711df3024b,0x1df7d5304113531d,0x146d530b61df4155,0x73a81df44321b1df,0x8d032e032375f263,0x3e025d61df214410,0x2332144100b5f044,0x5c5f573f1e052e0,0xe0ad2375f267761e,0x1e0ade1f83f073f2,0xf58f05f4af0e0df3,0x1f0303002f0f1f93,0x30044e6f007f0206,0x8af77f0fe0df080f,0x20071df003147af,0xf4405300171df303,0x91df522b1df00390,0x11df003791df0506,0xc01dfd01df71440a,0x761410751df02c3f,0x3491df040391df5,0xf0809030031006f0,0x203500ab3302043,0xf01d30e3fcd205f3,0xf302b8f14209f0d,0xccdbc0f30144010b,0xd52f301410731df0,0x831df004030abb,0xabb0fab35332f003,0x30ab30141040c0f,0x3b1df6d302361df2,0xac42f03281df0402,0x30191df035091df,0xe0f5e44e0871df3e,0xf15f55f150362f55,0xf38f25fe4f4dd448,0x3ed1430034001114,0x79f817f8282230fd,0x101f822822ed824f,0x1211f1438f9af414,0x21151cb141721df4,0x111f92f01fa2f112,0x32b2f0331291df,0x1d71df5ed4140013,0xdf00131f4192f414,0x685f003262241081,0x62262e71df68a1df,0xf0231fed2a2f621f,0xd2f28f45f3af2e0d,0x28faaf03033c2f6c,0x10f3ec300336f47f,0x9f2f874fe2f2ec03,0xe200f13f864f9c9f,0x1df42200f2fb51f0,0x30f9cb3003414302,0x299730f9cb9319f3,0xeb89801f98829b6f,0xdf360e38383fb20f,0x889f82061f233631,0x51df1856f846f09f,0xf741df941df4113c,0x9f333f5b830032a9,0x23f29f633f5b8836,0x982288b9fd6f8288,0x8380e38876f8866f,0x2fd021c924f93373,0xf3631df39b1f959f,0x8980e3d8f3d8f36c,0xfa6f0243f27c23f9,0x353f0401143374,0x261f303253f46f93,0xf237f82966f0e282,0x671df443149bc9c6,0x303271df5030371f,0x30300110303281f0,0x730b5f0f6ffd0020,0xed53f26cf38cf363,0x1f203f0900a4f082,0x1e3073f0b4fec28,0x31e298981e21e30e,0x29fd8f3d8f0e38cf,0xf94f98939f49f80c,0x3310f202e2f99f16,0xdcf39393771f56f9,0xe9876f890b771df9,0xf8884f29251f27f0,0xf43f303a6f99f281,0x1e2989820f27f237,0x37cf3002200f200f,0x226f090086f080,0xe01e30201e30310f,0x31e030f9b71f33f3,0x7f1e21e30e20221e,0x14411e257f2ce9f6,0xdf5587f1e020fd00,0x11df4fd2e00e4e61,0xfa120e12a14441ff,0xa22aa2aa8b91f1b7,0x2114fbd4fac4f11f,0x8f1491f3ca215f14,0x8f55fb7fd7f2addc,0xf031df6c2cfe7f4c,0xcfd7f1b1be21dff1,0x5c1be7f1b64f2afe,0x78f03141dcb51df1,0x141421c4f1afbaf2,0xa1c8f414f2da225f,0xdf8b1df2ad5f5afa,0xfa14411402f30e21,0x21df9b1df5d48f35,0xab1df245f302003f,0x87f1430c2f031df,0x131dfbb1df061df0,0xec97ff7f30033003,0x4f0e455f1c5f58f2,0xe2aa2230032511e,0xf6af5a961df14225,0x200fa1f22cfacf62,0xdf03331dfdb1df0e,0x1d7fa15c7f18fb61,0xff4f0ea0bafcf551,0xeb1df7caf6aa2251,0x32a1f431df62af7,0xa7f08f235f2275f0,0xe2a1f2ec2d4ff4f,0x1e2e7f88fe1f68f,0x88f1c8fe4f2291f5,0xdf93fab1dfd2facf,0xae5f1e0df0b0b8b1,0x3d0b88f0bf2fcafa,0xf03344f4410b1e41,0x8f0e40b211230012,0x14415584fa8f49,0xf1e023321e02010f,0x22014410eaf5510,0x31e22bf3bf223003,0xa31df440e040e143,0xffc2b2b15bf4112b,0xfc143032591df2b0,0x3b1441d51df00230,0x10e01414b21df114,0xdf143b3b8bf9bf1e,0xf41003b145114c41,0x61df24b71df25b65,0x24b1df3041851df2,0xf200418ba51df454,0x1df3aa1df3032385,0x3765f0010173b95,0xba1df7062385f20e,0xf06721f73b651df7,0x409740f7bbf0e063,0x3b03f2e02e42e01e,0xdf71e097f3b201df,0x1df7063f03b7101,0xdf3b003f0001df73,0x2b4141e0a7f3b401,0x15411311df110404,0xc0fcbc4fcbfcbdbf,0xe01df91424971df2,0xf142461df14122bf,0x14301004a57f011d,0x4300325b1dfebfcb,0x30f417dbf541df00,0x51df91f1455351df,0x1df8b2255ebf4155,0x51518bcbf92f8b45,0xdf727791fa20ffbf,0xf00722776b1dff71,0x7901dfa2f766641d,0xbd4ffbf30f94c676,0x1e41e01e4545128,0xc7f55411df26f2e,0x42dc181df20112e,0xb11df3c11df1e140,0xe30e20221e1331af,0x20e11cf111e25e11,0xfa3f321dfe11df1e,0x3e28bf5e1211121d,0x1130031e22e10cf1,0xe11cf0cf119bf112,0x7d421df221df3e21,0x81df3031891df1bd,0x2921df4b14221dfe,0x821df001421df530,0xf411cf0cf2e14141,0xdf46b0b41e0b721d,0xf131df1bde144a21,0xcf1b13f36f1b431d,0x331dff21dfe4f1b2,0xdf21581df1e3fc1f,0x51b11df530412561,0x20e0341cbfd11df1,0xdf3ca1df3032395f,0x3dbf6404002b6c11,0x62395f20e0931df0,0xdf6911df6da1df60,0xf663f060e02b6e31,0x31df08901df6341d,0x4f2e02e12e01e10c,0xdf0f7f2b041df2ba,0x2b6d31df61e0f31,0x811df6241df6063f,0x8f2b441df2b0a4f0,0x381df11e0141df00,0xf21418142e51df21,0x167fb41df142661d,0x130034b1430400,0x8b33f4165f6501df,0x6641711df14611df,0x601df00626b81df2,0x664cf6bbf663cf76,0xf11417bf412133f8,0x1410b15445b66f3c,0x98f476f4cf511df4,0x7e2be144e41df45b,0x5548b2f5f55051df,0xf86f2e01e11e02e1,0x251df018f55151d,0xfd81df21e401011e,0xf3951df441001241,0x41e21e43360f851d,0x411e21e30e20221e,0xe4a31df2248c10e,0x593e23003122148c,0x2032f0df2423bf,0x2305cf2861df303,0xfae9f7a1df41f9f0,0xf151dfe0f161dffa,0xf5250e21bf30411d,0x3e11b0e12255cf0b,0x61df11211df0e11b,0x6fa0f0b1dffa1dfa,0x1b1df24423003559,0x6bf4141c21df14bf,0x75f3550e375f0e34,0x3e1f3f32002330e0,0x9c2b1df61f3e010,0x7f55f61df2061f1e,0xf80f341410171df7,0xdf36cf02020d741d,0x3223007cf228f271,0xb8f3b1df0e37cf0e,0xf43f4e0831df4141,0x32043f1e005f361d,0x3b10e43bd1f0322,0xf30e4c41df440401,0x85f14d4b1df0e385,0x141f55a71df130e0,0xdf79fe71df42423e,0x414411300338fd71,0xdf5b1dff71df0e41,0x5f461dfb6fc3f6b1,0x102b2e122130031,0x311311df0e12b101,0xf478f561df0e395f,0xdc55481df430e095,0xdf121244212132f3,0x348f781dfc6f981,0xf7e142f881df4430,0xfa9fd6fb81dfe51d,0x24300325f661dfb9,0x53f412034d3f4342,0xf37f418b40013003,0x881df4141415781d,0xe260e2400c81df5,0x53f26273cf7e31df,0x7981df30095f35f2,0x82f5cf03572f770f,0xf31df04b367330,0xbf551e030332a5f2,0x5a1df00251df04be,0xe203f0f0300eaf03,0xb01df55841df1e31,0x4a21df41e34e2022,0xa1df331e4e41df6e,0xe36af55161df0e36,0x1df391df41413501,0xe6f03e17e04e20c0,0xf691df77f2e91df2,0xe41410e045e07a,0x5e087f2f91df2f6f,0x410931df050a91df,0xfb91df3232b4f041,0xf0e08d0e08d2e058,0x3414190f3b2f921d,0x345f861df2e3a5f,0x22035a1df0330a5f,0xd91df030371f410,0x381f201df041df04,0x3e103035b91df030,0x5daf2528af507f0,0x4141d01df54e052e,0xe150e10b15e04e20,0x429af517f8a1df53,0x41df110503035342,0xf538cf4541415159,0x2023250e30202aa,0x21211e2414144335,0x1e454b21df220303,0x1df3aa1df0401051,0x101337e0df252526,0x55e81df7e25e1440,0xe15bf0e1030352f,0xf53ca1df51010105,0x3451e38e0df252ba,0x141e01df51150404,0x220300e320201e24,0x3035252e241418b5,0x55f81df7e29e1220,0xcf515158b0b0b04f,0x11210e5a525227f9,0x1df55a41df1e02e2,0xe01e21e02e22e0f0,0x1e11e02e22e01e43,0x61e02e22e01e13e0,0x141df0c31df767,0xf0a1df0b4f32a5f2,0x3e01e20ad2e0ad68,0x1df50f7a1dfb41df,0xe01e21e02e22e001,0xb1e01e202076763,0x90e764cf67341df7,0xfa8f272f4f9cf71f,0x6070703a1df72a1d,0xf401df441df31f26,0xe281f27676fbf9c,0xf83f0a1dfa1f2a1f,0xdf9e25e43e2030a5,0x1df0bbe4d0f557b1,0xbc9f47f0beb1dfbb,0xdf9b1df55f0bacf0,0xcd9ddb1]) s18_cfg s18_l_4 s18_n_4 rfl (by decide +kernel)
def s18_x_5 := toC16 s18_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_n_5 : 228 = s18_d_5.length := by decide +kernel
def s18_d_6:=[[w28,w2,w0,w1,w3],[w58,w2,w0,w1,w3],[w56,w2,w0,w1,w3],[w69,w2,w0,w1,w3],[w86,w2,w0,w1,w3],[w29,w2,w0,w1,w3],[w40,w2,w0,w1,w3],[w11,w2,w0,w1,w3],[w11,w2,w0,w3],[w6,w2,w0,w1,w3],[w26,w2,w0,w1,w3],[w63,w2,w0,w1,w3],[w18,w2,w0,w1,w3],[w49,w2,w0,w1,w3],[w50,w2,w0,w1,w3],[w12,w2,w0,w1,w3],[w2,w105,w0,w1,w3],[w2,w36,w0,w1,w3],[w2,w0,w30,w1,w3],[w2,w0,w38,w1,w3],[w2,w0,w1,w75,w3],[w2,w0,w1,w9,w3],[w2,w0,w1,w3,w33],[w2,w0,w1,w3,w7],[w2,w0,w1,w3,w61],[w2,w0,w9,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_6 : LevelN true s18_T 6 s18_d_6 := levelStep_fast (nl := 228) (nx := s18_x_5) (decHints s18_P 1083 [0x100e120e1fcf3e1,0xc2c7e11c2e141131,0x540f0c7cdb50f0d3,0xbf42212eb554c9b5,0x27bf04e21af11e2b,0xe2b8f220e0df3220,0x2d5560f5c8c4d3d1,0x4313b1f559c1d9e2,0xe320e328f3231343,0x3003cc5d8d7d0e00,0x1f3309d036d55c1f,0x100bc1e03370f55d,0xeaf3e020e038f0e0,0xe1012e01e1caf0e0,0x3f8c93ff1fad2e01,0x20010e044e002f08,0xf0e0faf0e065f0e0,0xdb80fa3f1e01e255,0x44e01e2022e012f,0x2e020e06af0e010e,0x2f0e5f90fc0fc3f3,0xe0a0febbdd3f1e02,0xd5fb1fe3fb0fb3f2,0x10100e142e1bc3e0,0x3e158f0e10bf0e13,0xf2f0fe0f204f6e12,0xf62fcd272f2d0f52,0x1343431390f5d82,0x8f0e31bf0e30e20e,0x6f033252fb2f24,0x201f7c34f11f33ad,0xc241f2020fb06c02,0x92f3b3f033fd033d,0x3d2f365ffb6c24f3,0x4f21f2d0f31f2a2f,0x42f14f254f2ed0c4,0x32f001df429f03f1,0x3f13fc9f1f2f00f4,0xf0e1f094f3ddb8f2,0xf84f2cd30f1e2320,0x6f36f10fe2f83f26,0x2a4f09f251fec9b5,0xd2223f13f2214fdc,0x422d5f70f46f16f1,0x22028f0df01e20e1,0xf0e2fe0df0e22af3,0x41439f12112211e7,0x6f49f7e241c14414,0x47af4240e0e5fcc8,0xf0e42bf0e40e120e,0x10e011441459f1d7,0x30a6f03441469f10,0x303e2f5c61f96f3,0xe420e48af421e4,0xf1404f1441e13404,0x6f2c1144114414b6,0xfed01f12f89ff6fc,0xf51fec2d17fb4fd6,0xe122e1a0f6d07fe6,0x1b9f311019f0df01,0x3f37f1e15bf3bf1e,0x147f1159f6e12115,0xc3f7d81f71f7e20e,0x41120e19af0e10e0,0xe1a9f0e12f0df0e1,0x3b6f4e10e01039f2,0xf3d57fd9f33067f0,0xbaf3e122f0303384,0x1411310100e120e1,0x1c7f1169f5e191f1,0x1fa3fd4fa7ff9f1e,0x10f60fb7f0af21f1,0x4212d3fc1fc4f97f,0xc3aff9f30033e212,0xe2c2f3220e0c6f3,0xe20e02076f0e24bf,0x9f3e212421203033,0x4af0af96ff1f08fd,0x2029bf04e2d6f40f,0x5af5e219f2264f32,0x1b0fd1f18ff7f1e2,0x491f141412e21121,0x2f278ff4f20e1441,0x43430f205f231fb,0xf44ac0e4aaf0e404,0x68f71fc0f8d15f68,0x334313431349f62f,0x6f4c25f97f302f00,0xf00e3238e0df323e,0x16f9c35ff7f33045,0x1410033a1f2e00e3,0xf2e04141043e0104,0xdaf08f74f2e02006,0x5f0e088f5e026f4d,0x67f02e0ff4f200b,0x42e077f010a6f2e,0x20f6f0d98fa7f43f,0x2a8f2030fb06c1e0,0xe09d0e045f1e009f,0xf10073f0e07e0df0,0x1c7f114141441447,0x80fabf98f3af2e41,0x6f56bf54af44f34f,0x5f33f420e42456f3,0x4041e0df434bd552,0x2f05f20e1f5f400e,0x7f61f93fdaf57f27,0x1ecf17fb4f56bf5b,0x263fa8f2499f1545,0x13f225af2254f41f,0x535f23f19f13f23f,0x3f350532e0dfe3f5,0x6f82f15f81f0e20f,0xf01007f55c4f1e08,0xffd2e027f042e0e4,0x66f2e02046f5518,0xf0f78f2035e0a1f0,0xf79fdcf0087fe9f2,0xc2f6c89f50fabfd4,0x5f08bfa4f263f2fb,12]) s18_cfg s18_l_5 s18_n_5 rfl (by decide +kernel)
def s18_x_6 := toC16 s18_d_6
theorem s18_n_6 : 26 = s18_d_6.length := rfl
def s18_d_7:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_7 : LevelN true s18_T 7 s18_d_7 := levelStep_fast (nl := 26) (nx := s18_x_6) (decHints s18_P 26 [0xc4d1d0d2c60fb1f,0xcac2d8cdbbc5c50f,0x4ceb5d3d40f3c9bc,0x1c7c70f9c]) s18_cfg s18_l_6 s18_n_6 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 8 := lowSearch s18_B s18_l_7 (by decide +kernel)

def s19_T : Nat := 12609708415564820222
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
def s19_Z : List SliceD := []
theorem s19_Z_ok : ∀ s ∈ s19_Z, SliceProp true s19_R s19_T s := fun _ h => by cases h
def s19_C : List (Nat × List (Nat × Nat × Nat)) := []
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,13,15],[0,8,12,14])
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192,32768]
def s19_QM : List Nat := [1,256,4096,16384]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 0 0 15 12 4 16 18764998447377 281474976710655 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
def s19_P : List (List Nat) := []
def s19_d_3:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T : Nat := 39970056587575438
def s20_R : List Nat := [0,1,2,3]
def s20_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (71777214294589695,4,[0,1,2],false) := mkSlice (w := 0) s20_B s6_B s6_L (by decide +kernel)
def s20_Z : List SliceD := [(71777214294589695,4,[0,1,2],false)]
theorem s20_Z_ok : ∀ s ∈ s20_Z, SliceProp true s20_R s20_T s := by
  intro s hs
  unfold s20_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s20_s_0
  exact absurd hs (by simp)
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[1,2,3,7],[0,4,5,6,8,9,10,11,12,13,14,15])
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [2,4,8,128]
def s20_QM : List Nat := [1,16,32,64,256,512,1024,2048,4096,8192,16384,32768]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 4095 4 12 4096 68736258049 281474976710655 s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
def s20_P : List (List Nat) := [[0]]
def s20_d_4:=[[w2,w0,w1,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_4 : LevelN true s20_T 4 s20_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [992]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T : Nat := 2305607164506352
def s21_R : List Nat := [0,1,2,3,4]
def s21_E : List (Nat × Nat × Nat) := [(0,18,19),(1,12,14),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (12297829382473034410,6,[2,1,4,3],false) := mkSlice (w := 1) s21_B s14_B s14_L (by decide +kernel)
def s21_Z : List SliceD := [(12297829382473034410,6,[2,1,4,3],false)]
theorem s21_Z_ok : ∀ s ∈ s21_Z, SliceProp true s21_R s21_T s := by
  intro s hs
  unfold s21_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s21_s_0
  exact absurd hs (by simp)
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[4,5,6,7,12,13,19],[0,1,2,3,8,9,10,11,14,15,16,17,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [16,32,64,128,4096,8192,524288]
def s21_QM : List Nat := [1,2,4,8,256,512,1024,2048,16384,32768,65536,131072,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 33554431 7 25 33554432 (ofL [1125899940397057,1099511660544,1073741856]) (ofL [1152921504606846975,1152921504606846975,36028797018963967]) s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
def s21_P : List (List Nat) := [[0]]
def s21_d_6:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_6 : LevelN true s21_T 6 s21_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 2 [0x20fe0]) s21_cfg (LevelN_nil true s21_T 5) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 7 := lowSearch s21_B s21_l_6 (by decide +kernel)

def s22_T : Nat := 39000270151782026
def s22_R : List Nat := [0,1,2,3,4]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,2,10),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (18374966859414961920,5,[0,1,2,4],false) := mkSlice (w := 8) s22_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_1 : SliceProp true s22_R s22_T (281470681808895,5,[0,1,3,2],false) := mkSlice (w := 0) s22_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_2 : SliceProp true s22_R s22_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s22_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_3 : SliceProp true s22_R s22_T (1085102592571150095,4,[0,1,3,4],false) := mkSlice (w := 0) s22_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_s_4 : SliceProp true s22_R s22_T (868082074056920076,3,[0,3,4],false) := mkSlice (w := 2) s22_B s0_B s0_L (by decide +kernel)
def s22_Z : List SliceD := [(18374966859414961920,5,[0,1,2,4],false),(281470681808895,5,[0,1,3,2],false),(14757395258967641292,4,[0,2,3,4],false),(1085102592571150095,4,[0,1,3,4],false),(868082074056920076,3,[0,3,4],false)]
theorem s22_Z_ok : ∀ s ∈ s22_Z, SliceProp true s22_R s22_T s := by
  intro s hs
  unfold s22_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s22_s_4
  exact absurd hs (by simp)
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[])]
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,3,7,9,10,11,15,17,19,23],[0,2,4,5,6,8,12,13,14,16,18,20,21,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,8,128,512,1024,2048,32768,131072,524288,8388608]
def s22_QM : List Nat := [1,4,16,32,64,256,4096,8192,16384,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 5 5 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
def s22_P : List (List Nat) := [[0,1,2,3,5,6,4,7,8]]
def s22_d_4:=[[w2,w376,w1,w3,w4],[w2,w0,w249,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 0 []) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
theorem s22_n_4 : 2 = s22_d_4.length := rfl
def s22_d_5:=[[w69,w2,w0,w1,w3,w4],[w26,w2,w0,w1,w3,w4],[w49,w2,w0,w1,w3,w4],[w2,w0,w1,w75,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_5 : LevelN true s22_T 5 s22_d_5 := levelStep_fast (nl := 2) (nx := s22_x_4) (decHints s22_P 4 [0x3542]) s22_cfg s22_l_4 s22_n_4 rfl (by decide +kernel)
def s22_x_5 := toC16 s22_d_5
theorem s22_n_5 : 4 = s22_d_5.length := rfl
def s22_d_6:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_6 : LevelN true s22_T 6 s22_d_6 := levelStep_fast (nl := 4) (nx := s22_x_5) (decHints s22_P 26 [0x231e11e034835227,0xe01e11e01e11e026,3]) s22_cfg s22_l_5 s22_n_5 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 7 := lowSearch s22_B s22_l_6 (by decide +kernel)

def s23_T : Nat := 48108761917352618
def s23_R : List Nat := [0,1,2,3,4]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,12,14),(2,10,14),(3,6,14),(4,9,25)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (14757395258967641292,4,[0,2,3,4],false) := mkSlice (w := 2) s23_B s16_B s16_L (by decide +kernel)
def s23_Z : List SliceD := [(14757395258967641292,4,[0,2,3,4],false)]
theorem s23_Z_ok : ∀ s ∈ s23_Z, SliceProp true s23_R s23_T s := by
  intro s hs
  unfold s23_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s23_s_0
  exact absurd hs (by simp)
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,5,7,9,11,13,14,15,17,19,21,23],[0,2,4,6,8,10,12,16,18,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,32,128,512,2048,8192,16384,32768,131072,524288,2097152,8388608]
def s23_QM : List Nat := [1,4,16,64,256,1024,4096,65536,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
def s23_P : List (List Nat) := [[0]]
def s23_d_4:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_4 : LevelN true s23_T 4 s23_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 1 [0]) s23_cfg (LevelN_nil true s23_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 5 := lowSearch s23_B s23_l_4 (by decide +kernel)

def s24_T : Nat := 53124811273845948
def s24_R : List Nat := [0,1,2,3,4]
def s24_E : List (Nat × Nat × Nat) := [(0,6,7),(1,0,2),(2,0,4),(3,18,26),(4,10,26)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (6148914691236517205,5,[1,2,3,4],false) := mkSlice (w := 0) s24_B s7_B s7_L (by decide +kernel)
def s24_Z : List SliceD := [(6148914691236517205,5,[1,2,3,4],false)]
theorem s24_Z_ok : ∀ s ∈ s24_Z, SliceProp true s24_R s24_T s := by
  intro s hs
  unfold s24_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s24_s_0
  exact absurd hs (by simp)
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[2,3,4,5,7,10,11,12,13,15,18,19,20,21,23],[0,1,6,8,9,14,16,17,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [4,8,16,32,128,1024,2048,4096,8192,32768,262144,524288,1048576,2097152,8388608]
def s24_QM : List Nat := [1,2,64,256,512,16384,65536,131072,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
def s24_P : List (List Nat) := [[0]]
def s24_d_5:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_5 : LevelN true s24_T 5 s24_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 2 [0x6e0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T : Nat := 9869920026297434104
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (12297829382473034410,4,[1,2,3,4],false) := mkSlice (w := 1) s25_B s19_B s19_L (by decide +kernel)
def s25_Z : List SliceD := [(12297829382473034410,4,[1,2,3,4],false)]
theorem s25_Z_ok : ∀ s ∈ s25_Z, SliceProp true s25_R s25_T s := by
  intro s hs
  unfold s25_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s25_s_0
  exact absurd hs (by simp)
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,27,31],[0,1,2,16,17,18,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,134217728,2147483648]
def s25_QM : List Nat := [1,2,4,65536,131072,262144,16777216,33554432,67108864,268435456,536870912,1073741824]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 1 1 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
def s25_P : List (List Nat) := [[0]]
def s25_d_4:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T : Nat := 9852728973014592716
def s26_R : List Nat := [0,1,2,3,4]
def s26_E : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,9,13),(3,5,13),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s26_s_0 : SliceProp true s26_R s26_T (17361641481138401520,8,[0,1,3,4],false) := mkSlice (w := 4) s26_B s18_B s18_L (by decide +kernel)
def s26_Z : List SliceD := [(17361641481138401520,8,[0,1,3,4],false)]
theorem s26_Z_ok : ∀ s ∈ s26_Z, SliceProp true s26_R s26_T s := by
  intro s hs
  unfold s26_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s26_s_0
  exact absurd hs (by simp)
def s26_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[2,3,6,7,10,11,13,14,15,16,17,19,20,21,23,27,31],[0,1,4,5,8,9,12,18,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [4,8,64,128,1024,2048,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,134217728,2147483648]
def s26_QM : List Nat := [1,2,16,32,256,512,4096,262144,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 1 1 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
def s26_P : List (List Nat) := [[0]]
def s26_d_8:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_8 : LevelN true s26_T 8 s26_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 2 [0x20fe0]) s26_cfg (LevelN_nil true s26_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 9 := lowSearch s26_B s26_l_8 (by decide +kernel)

def s27_T : Nat := 153845728578540
def s27_R : List Nat := [0,1,2,3,4]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s27_s_0 : SliceProp true s27_R s27_T (281470681808895,8,[0,1,2,3],false) := mkSlice (w := 0) s27_B s18_B s18_L (by decide +kernel)
def s27_Z : List SliceD := [(281470681808895,8,[0,1,2,3],false)]
theorem s27_Z_ok : ∀ s ∈ s27_Z, SliceProp true s27_R s27_T s := by
  intro s hs
  unfold s27_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact s27_s_0
  exact absurd hs (by simp)
def s27_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,8,9,11,15],[0,1,4,10,12,13,14,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,256,512,2048,32768]
def s27_QM : List Nat := [1,2,16,1024,4096,8192,16384,65536,131072,262144,524288,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 1 1 8388607 9 23 8388608 (ofL [70368752566273,36028801313931776,2199023517696,16]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,134217727]) s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
def s27_P : List (List Nat) := [[0]]
def s27_d_8:=[[w2,w0,w1,w3,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_8 : LevelN true s27_T 8 s27_d_8 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 2 [0x20fe0]) s27_cfg (LevelN_nil true s27_T 7) rfl rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 9 := lowSearch s27_B s27_l_8 (by decide +kernel)

def stop_T : Nat := 579707314023222476
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,24,25),(1,0,2),(2,18,22),(3,17,25),(4,6,22),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (1085102592571150095,9,[0,1,4,3,5],false) := mkSlice (w := 0) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (18446462603027742720,9,[0,1,3,5,2],false) := mkSlice (w := 16) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (1085086035472220160,8,[0,1,3,5],false) := mkSlice (w := 16) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (3689348814741910323,7,[0,4,5,2,3],false) := mkSlice (w := 0) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (18374966859414961920,7,[1,0,5,4,2],false) := mkSlice (w := 8) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (71777214294589695,6,[0,1,5,4,2],false) := mkSlice (w := 0) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (2459565876494606882,6,[5,4,3,2],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,5,[1,0,3,4,2],false) := mkSlice (w := 0) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18446744069414584320,5,[2,4,3,1,0],true) := mkSlice (w := 32) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (723401728380766730,5,[1,4,5,3],false) := mkSlice (w := 1) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (5787213827046133840,5,[1,3,5,4],false) := mkSlice (w := 4) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (217020518514230019,5,[0,4,5,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (23925738098196565,5,[1,5,4,2],false) := mkSlice (w := 0) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (67555025218437360,5,[0,1,5,4],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (1080880403494997760,5,[1,0,4,5],false) := mkSlice (w := 8) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (6148820867675914240,5,[1,3,5,2],false) := mkSlice (w := 16) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (12297641735351828480,5,[1,3,5,2],false) := mkSlice (w := 17) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (3689292520605548544,5,[0,5,3,2],false) := mkSlice (w := 16) stop_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (71776119077928960,5,[0,1,5,2],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (18374686483949813760,5,[0,1,5,2],false) := mkSlice (w := 24) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (12249977906276641280,4,[1,5,4,2],false) := mkSlice (w := 9) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (2863311530,4,[1,3,4,2],false) := mkSlice (w := 1) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22 : SliceProp true stop_R stop_T (17361641477096079360,4,[4,3,1,0],true) := mkSlice (w := 36) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23 : SliceProp true stop_R stop_T (4278255360,4,[1,0,4,2],false) := mkSlice (w := 8) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24 : SliceProp true stop_R stop_T (18446462598732840960,4,[2,3,1,0],true) := mkSlice (w := 48) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25 : SliceProp true stop_R stop_T (1080863910820577280,4,[0,1,5],false) := mkSlice (w := 24) stop_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26 : SliceProp true stop_R stop_T (5519032976645,4,[1,3,5],false) := mkSlice (w := 0) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27 : SliceProp true stop_R stop_T (64424509455,4,[0,1,5],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28 : SliceProp true stop_R stop_T (144680345676153346,4,[4,5,3],false) := mkSlice (w := 1) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29 : SliceProp true stop_R stop_T (22518341739479120,4,[1,5,4],false) := mkSlice (w := 4) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30 : SliceProp true stop_R stop_T (2459528347070365696,4,[3,5,2],false) := mkSlice (w := 17) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31 : SliceProp true stop_R stop_T (723390690314813440,4,[1,3,5],false) := mkSlice (w := 17) stop_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32 : SliceProp true stop_R stop_T (23925373025976320,4,[1,5,2],false) := mkSlice (w := 16) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33 : SliceProp true stop_R stop_T (16557098926080,3,[3,1,0],true) := mkSlice (w := 32) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34 : SliceProp true stop_R stop_T (2852170240,3,[1,4,2],false) := mkSlice (w := 9) stop_B s0_B s0_L (by decide +kernel)
def stop_Z : List SliceD := [(1085102592571150095,9,[0,1,4,3,5],false),(18446462603027742720,9,[0,1,3,5,2],false),(1085086035472220160,8,[0,1,3,5],false),(3689348814741910323,7,[0,4,5,2,3],false),(18374966859414961920,7,[1,0,5,4,2],false),(71777214294589695,6,[0,1,5,4,2],false),(2459565876494606882,6,[5,4,3,2],false),(4294967295,5,[1,0,3,4,2],false),(18446744069414584320,5,[2,4,3,1,0],true),(723401728380766730,5,[1,4,5,3],false),(5787213827046133840,5,[1,3,5,4],false),(217020518514230019,5,[0,4,5,3],false),(23925738098196565,5,[1,5,4,2],false),(67555025218437360,5,[0,1,5,4],false),(1080880403494997760,5,[1,0,4,5],false),(6148820867675914240,5,[1,3,5,2],false),(12297641735351828480,5,[1,3,5,2],false),(3689292520605548544,5,[0,5,3,2],false),(71776119077928960,5,[0,1,5,2],false),(18374686483949813760,5,[0,1,5,2],false),(12249977906276641280,4,[1,5,4,2],false),(2863311530,4,[1,3,4,2],false),(17361641477096079360,4,[4,3,1,0],true),(4278255360,4,[1,0,4,2],false),(18446462598732840960,4,[2,3,1,0],true),(1080863910820577280,4,[0,1,5],false),(5519032976645,4,[1,3,5],false),(64424509455,4,[0,1,5],false),(144680345676153346,4,[4,5,3],false),(22518341739479120,4,[1,5,4],false),(2459528347070365696,4,[3,5,2],false),(723390690314813440,4,[1,3,5],false),(23925373025976320,4,[1,5,2],false),(16557098926080,3,[3,1,0],true),(2852170240,3,[1,4,2],false)]
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ s ∈ stop_Z, SliceProp true stop_R stop_T s := by
  intro s hs
  unfold stop_Z at hs
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_0
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_1
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_2
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_3
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_4
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_5
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_6
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_7
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_8
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_9
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_10
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_11
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_12
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_13
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_14
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_15
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_16
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_17
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_18
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_19
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_20
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_21
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_22
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_23
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_24
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_25
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_26
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_27
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_28
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_29
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_30
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_31
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_32
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_33
  rcases List.mem_cons.mp hs with rfl | hs
  · exact stop_s_34
  exact absurd hs (by simp)
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(6,[]),(5,[]),(12,[]),(4,[]),(8,[]),(7,[]),(23,[]),(13,[]),(10,[]),(20,[]),(18,[]),(15,[]),(21,[]),(11,[]),(27,[]),(26,[]),(14,[]),(34,[]),(17,[]),(0,[]),(9,[]),(1,[]),(29,[]),(32,[]),(4,[(1,0,2)]),(22,[]),(6,[(1,0,2)]),(6,[(2,0,2)]),(24,[]),(16,[]),(6,[(0,0,2)]),(19,[]),(33,[]),(4,[(2,0,2)]),(6,[(3,0,2)]),(28,[]),(3,[(3,2,4),(2,2,4)]),(30,[]),(0,[(3,1,3)]),(4,[(0,0,1)]),(0,[(1,1,4)]),(0,[(3,1,4)]),(25,[]),(0,[(1,1,3)]),(1,[(3,1,2)]),(26,[(1,0,1)]),(0,[(3,1,4),(3,5,0)]),(6,[(3,0,2),(2,0,2)]),(1,[(1,1,3)]),(1,[(3,1,3)]),(1,[(1,1,2)]),(4,[(3,0,1)]),(0,[(1,1,3),(0,5,4)]),(1,[(1,1,2),(0,5,3)]),(10,[(1,0,2)]),(26,[(1,0,2)]),(27,[(0,1,2)]),(1,[(3,1,3),(3,5,0)]),(13,[(0,1,2)]),(13,[(3,1,2)]),(27,[(3,1,2)]),(13,[(1,1,2)]),(27,[(1,1,2)]),(0,[(3,1,3),(3,1,4)]),(1,[(3,1,2),(3,1,3)]),(0,[(1,1,3),(2,5,4)]),(0,[(3,1,4),(1,5,0)]),(1,[(1,1,2),(2,5,3)]),(0,[(1,1,3),(0,0,5)]),(1,[(1,1,2),(0,0,5)]),(1,[(3,1,3),(1,5,0)]),(4,[(2,0,2),(2,1,5)]),(10,[(3,0,2)]),(26,[(3,0,2)]),(0,[(1,1,4),(1,1,3)]),(0,[(1,1,4),(3,1,3)]),(0,[(3,3,4),(1,5,1)]),(1,[(1,1,3),(1,1,2)]),(1,[(1,1,3),(3,1,2)]),(1,[(3,2,3),(1,5,1)]),(26,[(1,0,1),(0,3,2)]),(0,[(1,1,3),(0,0,5),(0,5,4)]),(1,[(1,1,2),(0,0,5),(0,5,3)]),(0,[(3,0,4)]),(0,[(3,3,4)]),(1,[(3,0,3)]),(1,[(3,2,3)]),(0,[(1,1,3),(3,1,4)]),(0,[(1,1,4),(0,3,4)]),(0,[(1,3,4),(3,1,5)]),(1,[(1,1,2),(3,1,3)]),(1,[(1,2,3),(3,1,5)]),(31,[]),(0,[(0,1,4)]),(0,[(1,0,4)]),(0,[(1,3,4)]),(0,[(2,1,4)]),(1,[(0,1,3)]),(1,[(1,0,3)]),(1,[(1,2,3)]),(1,[(2,1,3)]),(0,[(0,0,4)]),(0,[(0,3,4)]),(0,[(3,0,1)]),(1,[(3,0,1)]),(10,[(0,0,2)]),(26,[(0,0,2)]),(0,[(2,1,4),(1,5,0)]),(0,[(3,1,3),(3,5,4)]),(1,[(2,1,3),(1,5,0)]),(0,[(1,0,1)]),(1,[(1,0,1)]),(29,[(0,0,1)]),(0,[(1,0,1),(0,5,4)]),(0,[(1,1,3),(3,0,5)]),(0,[(1,1,4),(3,1,4)]),(1,[(1,0,1),(0,5,3)]),(1,[(1,1,2),(3,0,5)]),(1,[(3,1,2),(3,5,3)]),(0,[(1,1,3),(1,1,4),(0,5,4)]),(0,[(3,1,3),(3,5,4),(1,1,4)]),(1,[(1,1,2),(1,1,3),(0,5,3)]),(1,[(3,1,2),(3,5,3),(1,1,3)]),(0,[(0,0,3)]),(0,[(2,0,4)]),(0,[(2,3,4)]),(1,[(0,0,3)]),(1,[(0,2,3)]),(0,[(2,1,3),(3,5,4)]),(0,[(3,0,1),(3,5,4)]),(1,[(2,1,2),(3,5,3)]),(1,[(3,0,1),(3,5,3)]),(0,[(1,1,3),(3,1,4),(0,5,4)]),(0,[(3,1,3),(3,5,4),(3,1,4)]),(1,[(1,1,2),(3,1,3),(0,5,3)]),(1,[(3,1,2),(3,5,3),(3,1,3)]),(0,[(2,1,3)]),(1,[(1,0,2)]),(1,[(2,1,2)]),(13,[(2,1,2)]),(26,[(3,0,1)]),(27,[(2,1,2)]),(27,[(3,0,2)]),(0,[(0,0,1),(3,5,4)]),(0,[(1,1,3),(0,0,4)]),(0,[(1,1,3),(3,1,3)]),(0,[(3,1,4),(2,5,3)]),(0,[(3,3,4),(0,1,4)]),(1,[(0,0,1),(3,5,3)]),(1,[(1,1,2),(0,0,3)]),(1,[(1,1,2),(3,1,2)]),(1,[(1,1,3),(3,1,3)]),(1,[(3,1,3),(2,5,2)]),(1,[(3,2,3),(0,1,3)]),(1,[(3,2,3),(3,0,3)]),(4,[(0,0,1),(1,5,2)]),(0,[(1,1,3),(0,0,5),(3,6,4)]),(1,[(1,1,2),(0,0,5),(3,6,3)]),(0,[(0,0,1)]),(1,[(0,0,1)]),(1,[(0,0,2)]),(1,[(2,0,3)]),(1,[(2,2,3)]),(29,[(3,0,1)]),(0,[(0,1,4),(1,5,3)]),(0,[(0,3,4),(0,1,4)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(3,1,4)]),(0,[(1,0,1),(2,5,4)]),(0,[(1,0,4),(3,3,5)]),(0,[(1,1,3),(0,0,3)]),(0,[(1,1,3),(0,3,4)]),(0,[(1,1,4),(3,3,5)]),(0,[(1,3,4),(0,1,4)]),(0,[(1,3,4),(3,0,5)]),(0,[(2,0,4),(1,1,3)]),(0,[(2,0,4),(3,0,1)]),(0,[(2,0,4),(3,0,4)]),(0,[(2,1,3),(1,5,4)]),(0,[(2,1,4),(1,5,3)]),(0,[(2,1,4),(3,3,4)]),(0,[(2,3,4),(1,1,3)]),(0,[(2,3,4),(3,3,4)]),(0,[(3,0,1),(0,0,3)]),(0,[(3,0,1),(1,5,3)]),(0,[(3,0,4),(0,0,3)]),(0,[(3,1,3),(1,5,4)]),(0,[(3,1,4),(0,0,4)]),(0,[(3,1,4),(0,5,3)]),(0,[(3,1,4),(1,5,3)]),(0,[(3,3,4),(0,0,3)]),(0,[(3,3,4),(3,0,1)]),(0,[(3,3,4),(3,0,4)]),(0,[(3,3,4),(3,1,3)]),(0,[(3,3,4),(3,1,4)]),(1,[(0,1,3),(1,5,2)]),(1,[(0,2,3),(0,1,3)]),(1,[(0,2,3),(1,1,5)]),(1,[(0,2,3),(3,1,3)]),(1,[(1,0,1),(2,5,3)]),(1,[(1,0,3),(3,2,5)]),(1,[(1,1,2),(0,0,2)]),(1,[(1,1,2),(0,2,3)]),(1,[(1,1,3),(3,2,5)]),(1,[(1,2,3),(0,1,3)]),(1,[(1,2,3),(3,0,5)]),(1,[(2,0,3),(1,1,2)]),(1,[(2,0,3),(3,0,1)]),(1,[(2,0,3),(3,0,3)]),(1,[(2,1,2),(1,5,3)]),(1,[(2,1,3),(1,5,2)]),(1,[(2,1,3),(3,2,3)]),(1,[(2,2,3),(1,1,2)]),(1,[(2,2,3),(3,2,3)]),(1,[(3,0,1),(0,0,2)]),(1,[(3,0,1),(1,5,2)]),(1,[(3,0,3),(0,0,2)]),(1,[(3,1,3),(0,0,3)]),(1,[(3,1,3),(0,5,2)]),(1,[(3,1,3),(1,5,2)]),(1,[(3,2,3),(0,0,2)]),(1,[(3,2,3),(3,0,1)]),(1,[(3,2,3),(3,1,2)]),(1,[(3,2,3),(3,1,3)]),(2,[(3,1,3),(0,4,2)]),(3,[(0,4,2),(1,5,3)]),(3,[(0,4,2),(3,5,1)]),(0,[(0,0,3),(3,3,4),(1,6,1)]),(0,[(0,1,4),(3,3,4),(1,6,1)]),(0,[(1,1,3),(0,5,4),(3,6,5)]),(0,[(1,1,3),(1,1,4),(2,5,4)]),(0,[(1,1,3),(3,1,3),(0,5,4)]),(0,[(1,1,3),(3,1,4),(2,5,4)]),(0,[(2,3,4),(3,3,4),(1,6,1)]),(0,[(3,0,1),(3,3,4),(1,6,1)]),(0,[(3,0,1),(3,3,4),(1,6,5)]),(0,[(3,1,3),(3,3,4),(1,6,1)]),(0,[(3,1,4),(1,5,0),(0,3,4)]),(0,[(3,1,4),(1,5,0),(0,5,3)]),(0,[(3,1,4),(1,5,0),(2,5,3)]),(0,[(3,1,4),(1,5,0),(3,3,4)]),(1,[(0,0,2),(3,2,3),(1,6,1)]),(1,[(0,1,3),(3,2,3),(1,6,1)]),(1,[(1,1,2),(0,5,3),(3,6,5)]),(1,[(1,1,2),(1,1,3),(2,5,3)]),(1,[(1,1,2),(3,1,2),(0,5,3)]),(1,[(1,1,2),(3,1,3),(2,5,3)]),(1,[(2,2,3),(3,2,3),(1,6,1)]),(1,[(3,0,1),(3,2,3),(1,6,1)]),(1,[(3,0,1),(3,2,3),(1,6,5)]),(1,[(3,1,2),(3,2,3),(1,6,1)]),(1,[(3,1,3),(1,5,0),(0,2,3)]),(1,[(3,1,3),(1,5,0),(0,5,2)]),(1,[(3,1,3),(1,5,0),(2,5,2)]),(1,[(3,1,3),(1,5,0),(3,2,3)]),(2,[(3,1,3),(1,4,0),(0,4,2)]),(0,[(0,1,3)]),(0,[(1,0,3)]),(0,[(2,0,1)]),(0,[(2,0,3)]),(0,[(3,0,3)]),(1,[(0,1,2)]),(1,[(2,0,1)]),(1,[(2,0,2)]),(1,[(3,0,2)]),(14,[(1,0,3)]),(14,[(3,0,3)]),(19,[(1,1,2)]),(19,[(3,1,2)]),(0,[(0,0,1),(1,5,4)]),(0,[(1,1,4),(0,3,5)]),(0,[(1,3,4),(3,0,1)]),(0,[(1,3,4),(3,1,4)]),(0,[(2,0,3),(3,1,4)]),(0,[(2,0,4),(3,1,4)]),(0,[(2,3,4),(0,1,4)]),(0,[(2,3,4),(3,1,4)]),(0,[(3,1,4),(0,0,3)]),(0,[(3,1,4),(0,5,0)]),(0,[(3,1,4),(3,5,3)]),(0,[(3,3,4),(1,0,1)]),(1,[(0,0,1),(1,5,3)]),(1,[(1,0,3),(3,2,3)]),(1,[(1,2,3),(3,0,1)]),(1,[(1,2,3),(3,0,3)]),(1,[(1,2,3),(3,1,3)]),(1,[(2,0,2),(3,1,3)]),(1,[(2,0,3),(3,1,3)]),(1,[(2,2,3),(0,1,3)]),(1,[(2,2,3),(3,1,3)]),(1,[(3,1,2),(1,5,3)]),(1,[(3,1,3),(0,0,2)]),(1,[(3,1,3),(0,5,0)]),(1,[(3,1,3),(3,5,2)]),(1,[(3,2,3),(1,0,1)]),(3,[(1,4,2),(0,1,5)]),(3,[(1,4,2),(3,3,5)]),(6,[(0,0,2),(1,4,3)]),(6,[(0,0,2),(3,4,1)]),(27,[(3,1,2),(1,3,0)]),(0,[(0,0,3),(1,1,3),(0,6,4)]),(0,[(0,0,4),(1,1,3),(3,5,6)]),(0,[(0,1,4),(0,3,4),(1,1,6)]),(0,[(1,0,1),(0,5,4),(3,3,4)]),(0,[(1,0,1),(3,3,4),(1,6,1)]),(0,[(1,0,1),(3,3,4),(3,6,5)]),(0,[(1,1,3),(0,0,5),(1,1,4)]),(0,[(1,1,3),(0,0,5),(1,6,4)]),(0,[(1,1,3),(0,0,5),(3,1,4)]),(0,[(1,1,3),(2,3,4),(0,5,4)]),(0,[(1,1,3),(3,1,4),(3,6,0)]),(0,[(1,1,4),(3,1,4),(3,6,0)]),(0,[(2,1,4),(1,5,0),(3,3,4)]),(0,[(2,3,4),(3,3,4),(0,1,4)]),(0,[(3,0,1),(1,3,4),(3,5,6)]),(0,[(3,0,1),(3,5,4),(0,0,3)]),(0,[(3,0,1),(3,5,4),(2,0,6)]),(0,[(3,1,3),(1,5,4),(3,1,4)]),(0,[(3,1,4),(0,5,3),(1,6,1)]),(0,[(3,1,4),(1,5,0),(1,3,4)]),(0,[(3,1,4),(1,5,0),(1,5,3)]),(0,[(3,1,4),(1,5,0),(2,3,4)]),(0,[(3,1,4),(1,5,0),(3,5,3)]),(0,[(3,1,4),(2,5,3),(1,6,1)]),(0,[(3,1,4),(2,5,3),(3,5,3)]),(0,[(3,1,4),(3,5,0),(2,5,3)]),(0,[(3,1,4),(3,5,0),(3,6,4)]),(0,[(3,3,4),(3,0,1),(0,0,3)]),(1,[(0,0,2),(1,1,2),(0,6,3)]),(1,[(0,0,3),(1,1,2),(3,5,6)]),(1,[(0,1,3),(0,2,3),(1,1,6)]),(1,[(1,0,1),(0,5,3),(3,2,3)]),(1,[(1,0,1),(3,2,3),(1,6,1)]),(1,[(1,0,1),(3,2,3),(3,6,5)]),(1,[(1,1,2),(0,0,5),(1,1,3)]),(1,[(1,1,2),(0,0,5),(1,6,3)]),(1,[(1,1,2),(0,0,5),(3,1,3)]),(1,[(1,1,2),(2,2,3),(0,5,3)]),(1,[(1,1,2),(3,1,3),(3,6,0)]),(1,[(1,1,3),(3,1,3),(3,6,0)]),(1,[(2,1,3),(1,5,0),(3,2,3)]),(1,[(2,2,3),(3,2,3),(0,1,3)]),(1,[(3,0,1),(1,2,3),(3,5,6)]),(1,[(3,0,1),(3,5,3),(0,0,2)]),(1,[(3,0,1),(3,5,3),(2,0,6)]),(1,[(3,1,2),(1,5,3),(3,1,3)]),(1,[(3,1,2),(3,1,3),(3,6,0)]),(1,[(3,1,3),(0,5,2),(1,6,1)]),(1,[(3,1,3),(1,5,0),(1,2,3)]),(1,[(3,1,3),(1,5,0),(1,5,2)]),(1,[(3,1,3),(1,5,0),(2,2,3)]),(1,[(3,1,3),(1,5,0),(3,5,2)]),(1,[(3,1,3),(2,5,2),(1,6,1)]),(1,[(3,1,3),(2,5,2),(3,5,2)]),(1,[(3,1,3),(3,5,0),(2,5,2)]),(1,[(3,1,3),(3,5,0),(3,6,3)]),(1,[(3,2,3),(3,0,1),(0,0,2)]),(10,[(2,0,2)]),(26,[(2,0,2)]),(27,[(3,0,1)]),(29,[(2,0,1)]),(0,[(0,0,1),(1,5,3)]),(0,[(0,0,1),(3,5,3)]),(0,[(0,0,3),(1,5,1)]),(0,[(0,0,3),(1,5,4)]),(0,[(0,0,3),(3,5,4)]),(0,[(0,0,4),(1,5,1)]),(0,[(0,1,3),(1,5,4)]),(0,[(0,1,3),(3,5,4)]),(0,[(0,1,4),(3,5,3)]),(0,[(1,0,1),(0,0,4)]),(0,[(1,0,4),(0,0,4)]),(0,[(1,0,4),(0,3,5)]),(0,[(1,1,4),(0,0,3)]),(0,[(1,1,4),(0,0,4)]),(0,[(1,1,4),(0,0,5)]),(0,[(1,1,4),(0,1,4)]),(0,[(1,1,4),(2,0,3)]),(0,[(1,1,4),(3,3,4)]),(0,[(1,3,4),(0,0,5)]),(0,[(1,3,4),(0,3,4)]),(0,[(1,3,4),(1,0,1)]),(0,[(1,3,4),(3,1,3)]),(0,[(2,0,3),(1,5,1)]),(0,[(2,0,3),(1,5,4)]),(0,[(2,0,3),(3,5,4)]),(0,[(2,0,4),(1,5,1)]),(0,[(2,1,4),(0,3,4)]),(0,[(2,1,4),(3,1,4)]),(0,[(2,1,4),(3,5,0)]),(0,[(2,1,4),(3,5,3)]),(0,[(2,3,4),(1,5,1)]),(0,[(3,0,1),(1,5,4)]),(0,[(3,0,1),(3,5,3)]),(0,[(3,0,3),(1,5,4)]),(0,[(3,0,3),(3,5,4)]),(1,[(0,0,1),(1,5,2)]),(1,[(0,0,1),(3,5,2)]),(1,[(0,0,2),(1,5,1)]),(1,[(0,0,2),(1,5,3)]),(1,[(0,0,2),(3,5,3)]),(1,[(0,0,3),(1,5,1)]),(1,[(0,1,2),(1,5,3)]),(1,[(0,1,2),(3,5,3)]),(1,[(0,1,3),(3,5,2)]),(1,[(1,0,1),(0,0,3)]),(1,[(1,0,3),(0,0,3)]),(1,[(1,0,3),(0,2,5)]),(1,[(1,1,3),(0,0,2)]),(1,[(1,1,3),(0,0,3)]),(1,[(1,1,3),(0,0,5)]),(1,[(1,1,3),(0,1,3)]),(1,[(1,1,3),(0,2,3)]),(1,[(1,1,3),(0,2,5)]),(1,[(1,1,3),(2,0,2)]),(1,[(1,1,3),(3,2,3)]),(1,[(1,2,3),(0,0,5)]),(1,[(1,2,3),(0,2,3)]),(1,[(1,2,3),(1,0,1)]),(1,[(1,2,3),(3,1,2)]),(1,[(2,0,2),(1,5,1)]),(1,[(2,0,2),(1,5,3)]),(1,[(2,0,2),(3,5,3)]),(1,[(2,0,3),(1,5,1)]),(1,[(2,1,3),(0,2,3)]),(1,[(2,1,3),(3,1,3)]),(1,[(2,1,3),(3,5,0)]),(1,[(2,1,3),(3,5,2)]),(1,[(2,2,3),(1,5,1)]),(1,[(3,0,1),(1,5,3)]),(1,[(3,0,1),(3,5,2)]),(1,[(3,0,2),(1,5,3)]),(1,[(3,0,2),(3,5,3)]),(6,[(1,2,0),(0,1,4)]),(6,[(1,2,0),(3,3,4)]),(27,[(2,1,2),(1,3,0)]),(0,[(0,0,3),(1,1,4),(3,5,6)]),(0,[(0,0,3),(1,5,1),(0,6,4)]),(0,[(0,0,3),(1,5,1),(3,3,4)]),(0,[(0,0,3),(1,5,1),(3,6,4)]),(0,[(0,0,3),(1,5,4),(1,1,3)]),(0,[(0,0,3),(1,5,4),(3,1,4)]),(0,[(0,0,3),(1,5,4),(3,1,6)]),(0,[(0,0,3),(3,1,4),(1,6,5)]),(0,[(0,0,3),(3,5,4),(1,1,3)]),(0,[(0,0,3),(3,5,4),(1,1,4)]),(0,[(0,0,3),(3,5,4),(1,6,1)]),(0,[(0,0,3),(3,5,4),(3,1,4)]),(0,[(0,0,4),(1,0,4),(3,5,6)]),(0,[(0,0,4),(1,5,1),(3,1,4)]),(0,[(0,1,4),(1,1,4),(3,5,6)]),(0,[(0,1,4),(1,3,4),(0,0,6)]),(0,[(0,1,4),(1,3,4),(3,5,6)]),(0,[(0,1,4),(2,3,4),(1,6,5)]),(0,[(0,3,4),(1,1,5),(1,3,4)]),(0,[(0,3,4),(1,3,4),(3,1,6)]),(0,[(0,3,4),(1,3,4),(3,5,6)]),(0,[(1,0,1),(0,0,4),(3,6,5)]),(0,[(1,0,1),(0,5,4),(1,3,4)]),(0,[(1,0,1),(1,3,4),(0,5,6)]),(0,[(1,0,1),(2,5,4),(3,3,4)]),(0,[(1,1,3),(0,0,5),(1,6,1)]),(0,[(1,1,3),(0,3,4),(1,1,6)]),(0,[(1,1,3),(2,3,4),(1,6,1)]),(0,[(1,1,3),(3,1,3),(1,6,4)]),(0,[(1,1,3),(3,1,3),(2,5,4)]),(0,[(1,1,3),(3,1,3),(3,1,4)]),(0,[(1,1,3),(3,1,3),(3,6,4)]),(0,[(1,1,4),(0,3,4),(0,1,4)]),(0,[(1,1,4),(0,3,4),(3,6,5)]),(0,[(1,1,4),(1,1,3),(3,1,3)]),(0,[(1,1,4),(1,1,3),(3,1,4)]),(0,[(1,1,4),(3,1,3),(3,1,4)]),(0,[(1,1,4),(3,1,4),(1,6,0)]),(0,[(1,1,4),(3,3,4),(3,6,5)]),(0,[(2,0,3),(1,1,4),(3,5,6)]),(0,[(2,0,3),(1,5,1),(0,6,4)]),(0,[(2,0,3),(1,5,1),(1,1,4)]),(0,[(2,0,3),(1,5,1),(3,6,4)]),(0,[(2,0,3),(1,5,4),(3,1,4)]),(0,[(2,0,3),(1,5,4),(3,1,6)]),(0,[(2,0,3),(3,1,4),(1,5,6)]),(0,[(2,0,3),(3,5,4),(1,1,4)]),(0,[(2,0,3),(3,5,4),(1,1,6)]),(0,[(2,0,3),(3,5,4),(3,1,4)]),(0,[(2,0,4),(1,1,3),(3,5,6)]),(0,[(2,1,4),(1,5,0),(0,3,4)]),(0,[(2,1,4),(3,1,4),(1,5,6)]),(0,[(2,1,4),(3,1,4),(3,6,0)]),(0,[(2,3,4),(1,5,1),(3,0,6)]),(0,[(2,3,4),(1,5,1),(3,3,4)]),(0,[(3,0,1),(0,0,3),(1,6,4)]),(0,[(3,1,3),(1,3,4),(3,1,6)]),(0,[(3,1,3),(1,5,4),(1,1,4)]),(0,[(3,1,3),(1,5,4),(3,0,6)]),(0,[(3,1,3),(1,5,4),(3,5,4)]),(0,[(3,1,3),(3,5,4),(1,6,3)]),(0,[(3,1,4),(0,5,3),(1,5,3)]),(0,[(3,1,4),(0,5,3),(3,6,0)]),(0,[(3,1,4),(1,3,4),(0,0,6)]),(0,[(3,1,4),(2,5,3),(3,6,0)]),(0,[(3,1,4),(3,5,0),(1,5,3)]),(0,[(3,3,4),(3,0,4),(0,0,3)]),(1,[(0,0,2),(1,1,3),(3,5,6)]),(1,[(0,0,2),(1,5,1),(0,6,3)]),(1,[(0,0,2),(1,5,1),(3,2,3)]),(1,[(0,0,2),(1,5,1),(3,6,3)]),(1,[(0,0,2),(1,5,3),(1,1,2)]),(1,[(0,0,2),(1,5,3),(3,1,3)]),(1,[(0,0,2),(1,5,3),(3,1,6)]),(1,[(0,0,2),(3,1,3),(1,6,5)]),(1,[(0,0,2),(3,5,3),(1,1,2)]),(1,[(0,0,2),(3,5,3),(1,1,3)]),(1,[(0,0,2),(3,5,3),(1,6,1)]),(1,[(0,0,2),(3,5,3),(3,1,3)]),(1,[(0,0,3),(1,0,3),(3,5,6)]),(1,[(0,0,3),(1,5,1),(3,1,3)]),(1,[(0,1,3),(1,1,3),(3,5,6)]),(1,[(0,1,3),(1,2,3),(0,0,6)]),(1,[(0,1,3),(1,2,3),(3,5,6)]),(1,[(0,1,3),(2,2,3),(1,6,5)]),(1,[(0,2,3),(1,1,5),(1,2,3)]),(1,[(0,2,3),(1,2,3),(3,1,6)]),(1,[(0,2,3),(1,2,3),(3,5,6)]),(1,[(1,0,1),(0,0,3),(3,6,5)]),(1,[(1,0,1),(0,5,3),(1,2,3)]),(1,[(1,0,1),(1,2,3),(0,5,6)]),(1,[(1,0,1),(2,5,3),(3,2,3)]),(1,[(1,1,2),(0,0,5),(1,6,1)]),(1,[(1,1,2),(0,2,3),(1,1,6)]),(1,[(1,1,2),(2,2,3),(1,6,1)]),(1,[(1,1,2),(3,1,2),(1,6,3)]),(1,[(1,1,2),(3,1,2),(2,5,3)]),(1,[(1,1,2),(3,1,2),(3,1,3)]),(1,[(1,1,2),(3,1,2),(3,6,3)]),(1,[(1,1,3),(0,2,3),(0,1,3)]),(1,[(1,1,3),(0,2,3),(3,6,5)]),(1,[(1,1,3),(1,1,2),(3,1,2)]),(1,[(1,1,3),(1,1,2),(3,1,3)]),(1,[(1,1,3),(3,1,2),(3,1,3)]),(1,[(1,1,3),(3,1,3),(1,6,0)]),(1,[(1,1,3),(3,2,3),(3,6,5)]),(1,[(2,0,2),(1,1,3),(3,5,6)]),(1,[(2,0,2),(1,5,1),(0,6,3)]),(1,[(2,0,2),(1,5,1),(1,1,3)]),(1,[(2,0,2),(1,5,1),(3,6,3)]),(1,[(2,0,2),(1,5,3),(3,1,3)]),(1,[(2,0,2),(1,5,3),(3,1,6)]),(1,[(2,0,2),(3,1,3),(1,5,6)]),(1,[(2,0,2),(3,5,3),(1,1,3)]),(1,[(2,0,2),(3,5,3),(1,1,6)]),(1,[(2,0,2),(3,5,3),(3,1,3)]),(1,[(2,0,3),(1,1,2),(3,5,6)]),(1,[(2,1,3),(1,5,0),(0,2,3)]),(1,[(2,1,3),(3,1,3),(1,5,6)]),(1,[(2,1,3),(3,1,3),(3,6,0)]),(1,[(2,2,3),(1,5,1),(3,0,6)]),(1,[(2,2,3),(1,5,1),(3,2,3)]),(1,[(3,0,1),(0,0,2),(1,6,3)]),(1,[(3,1,2),(1,2,3),(3,1,6)]),(1,[(3,1,2),(1,5,3),(1,1,3)]),(1,[(3,1,2),(1,5,3),(3,0,6)]),(1,[(3,1,2),(1,5,3),(3,5,3)]),(1,[(3,1,2),(3,5,3),(1,6,2)]),(1,[(3,1,3),(0,5,2),(1,5,2)]),(1,[(3,1,3),(0,5,2),(3,6,0)]),(1,[(3,1,3),(1,2,3),(0,0,6)]),(1,[(3,1,3),(2,5,2),(3,6,0)]),(1,[(3,1,3),(3,5,0),(1,5,2)]),(1,[(3,2,3),(3,0,3),(0,0,2)])]
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[6,7,14,15,18,19,25,26,36,37,47,48,49,51,59],[9,13,16,17,23,24,29,30,45,46,50,52,53,56,57,63])
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [64,128,16384,32768,262144,524288,33554432,67108864,68719476736,137438953472,140737488355328,281474976710656,562949953421312,2251799813685248,576460752303423488]
def stop_QM : List Nat := [512,8192,65536,131072,8388608,16777216,536870912,1073741824,35184372088832,70368744177664,1125899906842624,4503599627370496,9007199254740992,72057594037927936,144115188075855872,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 570 570 65535 15 16 65536 (ofL [281479271743489,4503668347895824,72058693566333184,17592454483968]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
def stop_P : List (List Nat) := [[0,2,1,6,3,7,4,5,10,9,8,14,11,17,13,12],[15,27,26,22,24,23,30,18,25,16,34,28,32,31,19,21],[20,33,29,36,38,40,41,43,577,47,576,46,44,45,48,49],[35,42,50,39,52,53,54,55,56,57,625,58,575,582,59,60],[63,578,631,635,658,61,62,64,66,573,626,634,680,65,67,580],[598,623,650,651,660,68,69,70,71,74,75,81,570,579,587,595],[596,617,654,659,668,713,51,72,73,76,77,78,79,80,82,83],[87,583,584,585,586,589,590,591,612,641,653,662,665,715,84,85],[86,88,89,90,91,93,96,571,572,574,593,613,614,616,619,621],[632,647,652,661,667,675,676,679,681,701,759,786,799,94,95,97],[98,99,100,588,600,603,604,615,618,627,628,629,630,633,644,646],[649,657,663,671,672,677,678,703,709,732,735,756,766,789,792,101],[102,103,104,107,108,109,581,592,594,597,599,606,610,611,620,622],[624,636,637,639,640,642,645,664,666,669,673,674,688,691,699,717],[726,733,734,736,738,742,752,754,767,768,772,777,787,791,809,824],[92,105,106,110,111,113,114,115,116,117,118,119,120,121,122,601],[602,605,609,638,643,648,656,670,687,689,690]]
def stop_d_4:=[[w214,w2,w54,w13,w31],[w284,w2,w0,w4,w5],[w39,w17,w68,w19,w4],[w26,w235,w13,w31,w5],[w64,w237,w0,w31,w19],[w117,w0,w31,w122,w5],[w17,w68,w31,w19,w4],[w2,w13,w90,w31,w122],[w53,w13,w31,w122,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_4 : LevelN true stop_T 4 stop_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide +kernel)
def stop_x_4 := toC16 stop_d_4
theorem stop_n_4 : 9 = stop_d_4.length := rfl
def stop_d_5:=[[w263,w2,w54,w13,w1,w4],[w214,w2,w54,w13,w1,w4],[w25,w39,w2,w54,w13,w4],[w25,w2,w54,w13,w31,w4],[w55,w39,w2,w0,w14,w4],[w55,w2,w0,w14,w31,w4],[w73,w23,w0,w1,w4,w16],[w73,w2,w0,w78,w1,w4],[w266,w2,w0,w1,w4,w5],[w84,w39,w2,w0,w4,w5],[w84,w2,w0,w14,w1,w4],[w84,w2,w0,w31,w4,w5],[w168,w151,w0,w1,w4,w5],[w15,w151,w0,w1,w4,w5],[w280,w26,w13,w1,w4,w5],[w281,w64,w0,w1,w19,w4],[w218,w53,w0,w80,w3,w5],[w283,w2,w0,w13,w4,w5],[w286,w2,w0,w13,w4,w5],[w29,w117,w0,w1,w4,w5],[w29,w2,w13,w90,w1,w4],[w29,w53,w13,w1,w4,w5],[w39,w6,w2,w19,w4,w8],[w39,w10,w17,w0,w19,w4],[w39,w27,w2,w21,w4,w5],[w39,w67,w131,w3,w4,w5],[w39,w67,w23,w3,w4,w5],[w39,w26,w12,w13,w4,w5],[w39,w64,w17,w0,w19,w4],[w39,w149,w0,w7,w4,w5],[w39,w23,w7,w4,w5,w8],[w39,w117,w0,w3,w4,w5],[w39,w17,w0,w19,w4,w91],[w39,w17,w0,w19,w4,w8],[w39,w17,w68,w7,w4,w5],[w39,w2,w202,w0,w4,w5],[w39,w2,w0,w160,w4,w5],[w39,w2,w44,w13,w4,w5],[w39,w2,w13,w45,w4,w5],[w39,w2,w13,w90,w3,w4],[w39,w2,w68,w7,w4,w5],[w39,w201,w0,w3,w4,w5],[w39,w119,w0,w3,w4,w5],[w39,w119,w0,w7,w4,w5],[w39,w53,w13,w3,w4,w5],[w173,w2,w0,w14,w4,w8],[w74,w64,w0,w1,w19,w4],[w74,w64,w1,w7,w4,w8],[w74,w17,w1,w19,w4,w8],[w6,w2,w158,w1,w4,w93],[w6,w2,w31,w19,w4,w8],[w305,w2,w0,w1,w3,w4],[w10,w17,w0,w31,w19,w4],[w10,w47,w0,w14,w1,w4],[w10,w2,w0,w78,w1,w4],[w10,w2,w13,w1,w4,w16],[w10,w2,w1,w21,w4,w16],[w70,w17,w0,w1,w19,w4],[w70,w2,w13,w1,w4,w5],[w70,w2,w1,w21,w4,w5],[w27,w23,w0,w14,w1,w4],[w27,w2,w14,w1,w4,w8],[w27,w2,w31,w21,w4,w5],[w27,w2,w1,w209,w4,w5],[w67,w131,w31,w3,w4,w5],[w67,w23,w31,w3,w4,w5],[w67,w344,w1,w3,w4,w5],[w26,w235,w13,w1,w4,w5],[w26,w12,w13,w31,w4,w5],[w225,w0,w14,w78,w1,w4],[w225,w0,w78,w1,w4,w5],[w101,w0,w78,w1,w4,w5],[w64,w237,w0,w1,w19,w4],[w64,w17,w0,w31,w19,w4],[w332,w13,w1,w3,w4,w5],[w149,w0,w31,w7,w4,w5],[w150,w12,w0,w13,w1,w4],[w116,w0,w13,w1,w4,w5],[w23,w31,w7,w4,w5,w8],[w152,w13,w45,w1,w4,w5],[w345,w0,w13,w1,w4,w5],[w117,w0,w31,w3,w4,w5],[w117,w0,w1,w122,w4,w5],[w17,w0,w68,w1,w19,w4],[w17,w0,w31,w19,w4,w91],[w17,w0,w31,w19,w4,w8],[w17,w0,w1,w19,w4,w137],[w17,w68,w31,w7,w4,w5],[w17,w68,w1,w19,w4],[w47,w0,w14,w1,w4,w8],[w47,w0,w13,w1,w4,w5],[w47,w0,w1,w19,w4,w5],[w48,w0,w14,w1,w4,w8],[w155,w0,w14,w1,w4,w8],[w2,w202,w0,w31,w4,w5],[w2,w158,w1,w21,w4,w5],[w2,w0,w386,w13,w1,w5],[w2,w0,w14,w1,w210,w8],[w2,w0,w78,w13,w1,w4],[w2,w0,w78,w1,w4,w8],[w2,w0,w13,w414,w1,w5],[w2,w0,w160,w31,w4,w5],[w2,w44,w13,w31,w4,w5],[w2,w13,w45,w31,w4,w5],[w2,w13,w90,w31,w3,w4],[w2,w13,w90,w1,w122,w4],[w2,w13,w203,w1,w4,w5],[w2,w68,w31,w7,w4,w5],[w201,w0,w31,w3,w4,w5],[w119,w0,w31,w3,w4,w5],[w119,w0,w31,w7,w4,w5],[w53,w13,w31,w3,w4,w5],[w53,w13,w1,w122,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 9) (nx := stop_x_4) (decHints stop_P 60 [0x4fdd933a0b12f12f,0x107b18bd4f8b23fd,0xc123fdddd00f8c03,0xc5be4f1e0fe0f5b8,0xb6b132b2de4f23ff,0xfc8b23f10f10f132,0xdcdcc4f9331d4ffc,0x60f60f8b]) stop_cfg stop_l_4 stop_n_4 rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_5 : 113 = stop_d_5.length := by decide +kernel
def stop_d_6_0:=[[w42,w73,w2,w0,w14,w1,w4],[w42,w10,w2,w0,w14,w1,w4],[w42,w10,w2,w1,w21,w4,w5],[w42,w2,w54,w1,w21,w4,w5],[w42,w2,w0,w14,w13,w1,w4],[w42,w2,w0,w14,w1,w4,w8],[w42,w2,w0,w13,w1,w4,w5],[w42,w2,w0,w1,w19,w4,w5],[w42,w2,w0,w1,w19,w4,w8],[w99,w15,w57,w0,w1,w4],[w99,w2,w0,w13,w1,w4,w5],[w167,w64,w0,w1,w7,w4],[w41,w64,w0,w1,w7,w4],[w139,w177,w2,w0,w1,w3,w4],[w139,w2,w51,w1,w3,w4,w8],[w213,w15,w2,w0,w1,w4],[w25,w84,w2,w0,w1,w4,w5],[w25,w15,w118,w0,w1,w4],[w25,w2,w54,w13,w1,w4],[w25,w2,w0,w14,w13,w1,w4],[w25,w2,w0,w14,w1,w4,w8],[w25,w2,w0,w1,w19,w4,w8],[w55,w6,w2,w0,w14,w1,w4],[w55,w6,w2,w0,w1,w4,w16],[w55,w2,w0,w14,w1,w4],[w55,w2,w0,w1,w19,w4,w8],[w55,w2,w0,w1,w21,w4,w5],[w55,w2,w0,w1,w21,w4,w8],[w73,w6,w23,w0,w1,w4,w5],[w73,w6,w2,w14,w1,w4,w8],[w73,w10,w2,w0,w1,w4,w16],[w73,w70,w2,w0,w1,w4,w5],[w84,w100,w2,w0,w1,w4,w5],[w84,w27,w2,w0,w1,w4,w5],[w84,w2,w0,w1,w20,w4,w5],[w84,w2,w0,w1,w21,w4,w5],[w84,w2,w0,w1,w4,w5],[w168,w65,w12,w0,w1,w4],[w269,w100,w2,w0,w1,w4,w5],[w141,w100,w2,w0,w1,w4,w5],[w141,w27,w2,w1,w20,w4,w5],[w215,w2,w0,w1,w21,w4,w5],[w15,w10,w2,w0,w1,w4,w16],[w15,w70,w2,w0,w1,w4,w5],[w15,w65,w12,w0,w1,w4],[w15,w49,w0,w1,w4,w5,w46],[w15,w116,w0,w1,w4,w5],[w15,w47,w0,w1,w4,w5],[w15,w2,w0,w203,w1,w4,w5],[w15,w2,w0,w1,w4,w127],[w85,w228,w2,w0,w1,w4,w5],[w85,w12,w104,w0,w1,w4,w5],[w85,w240,w2,w0,w1,w4,w5],[w273,w2,w0,w1,w4,w5],[w217,w2,w0,w1,w60,w4,w5],[w217,w2,w0,w1,w4,w5],[w274,w2,w0,w1,w4,w5],[w100,w2,w0,w1,w21,w4,w5],[w218,w10,w2,w0,w80,w3,w5],[w173,w6,w2,w0,w4,w5,w8],[w74,w64,w0,w1,w7,w4,w5],[w74,w17,w0,w1,w19,w4,w5],[w74,w17,w1,w7,w4,w5,w8],[w221,w26,w13,w1,w3,w4,w5],[w62,w10,w2,w0,w1,w4,w16],[w62,w27,w2,w0,w1,w4,w5],[w62,w101,w0,w1,w4,w5,w16],[w62,w2,w0,w1,w4,w16,w8],[w6,w175,w2,w0,w14,w1,w4],[w6,w10,w23,w0,w14,w1,w4],[w6,w10,w23,w0,w1,w4,w16],[w6,w10,w23,w1,w4,w5,w8],[w6,w10,w95,w0,w1,w4,w5],[w6,w10,w239,w0,w1,w4,w5],[w6,w10,w47,w0,w1,w4,w5],[w6,w10,w47,w0,w1,w4,w16],[w6,w10,w48,w0,w1,w4,w5],[w6,w10,w2,w0,w80,w1,w5],[w6,w10,w2,w0,w97,w4,w5],[w6,w10,w2,w14,w13,w1,w4],[w6,w10,w2,w14,w1,w4,w8],[w6,w10,w2,w13,w1,w4,w5],[w6,w10,w2,w1,w21,w4,w5],[w6,w10,w2,w1,w7,w4,w16],[w6,w10,w2,w1,w4,w16,w8],[w6,w10,w2,w1,w4,w16,w93],[w6,w27,w23,w0,w1,w4,w5],[w6,w27,w47,w0,w1,w4,w5],[w6,w27,w2,w1,w4,w5,w8],[w6,w27,w2,w1,w4,w16,w8],[w6,w179,w44,w1,w4,w5],[w6,w101,w1,w7,w4,w5,w16],[w6,w23,w0,w1,w124,w4,w5],[w6,w95,w0,w1,w4,w5,w8],[w6,w47,w0,w1,w4,w5,w8],[w6,w47,w0,w1,w4,w5,w93],[w6,w47,w0,w1,w4,w16,w8],[w6,w48,w0,w1,w4,w5,w8],[w6,w155,w0,w1,w4,w5,w8],[w6,w2,w158,w0,w1,w4,w16],[w6,w2,w0,w80,w1,w5,w8],[w6,w2,w0,w14,w1,w19,w4],[w6,w2,w0,w1,w19,w4,w16],[w6,w2,w0,w1,w210,w5,w8],[w6,w2,w0,w97,w4,w5,w8],[w6,w2,w44,w1,w4,w5,w8],[w6,w2,w14,w1,w7,w4,w8],[w6,w2,w1,w19,w21,w4,w5],[w6,w2,w1,w19,w4,w5,w8],[w6,w2,w1,w19,w4,w8],[w6,w2,w1,w21,w4,w5,w8],[w6,w2,w1,w7,w4,w16,w8],[w303,w67,w2,w1,w3,w4,w5],[w175,w2,w0,w14,w1,w3,w4],[w175,w2,w1,w3,w21,w4,w5],[w10,w27,w2,w0,w14,w1,w4],[w10,w67,w131,w1,w3,w4,w5],[w10,w23,w0,w1,w3,w4,w16],[w10,w17,w0,w1,w19,w4],[w10,w47,w0,w1,w3,w4,w5],[w10,w47,w0,w1,w3,w4,w16],[w10,w2,w0,w14,w1,w4,w16],[w10,w2,w0,w1,w20,w4,w16],[w70,w233,w0,w1,w3,w4,w5],[w70,w17,w0,w1,w3,w4,w5],[w70,w17,w0,w1,w7,w4,w5],[w70,w32,w0,w1,w3,w4,w5],[w70,w48,w0,w1,w3,w4,w5],[w70,w2,w0,w1,w20,w4,w5],[w27,w23,w0,w1,w3,w4,w5],[w27,w47,w0,w1,w3,w4,w5],[w27,w2,w0,w14,w1,w4,w5],[w27,w2,w0,w1,w109,w4,w5],[w27,w2,w0,w1,w60,w4,w5],[w27,w2,w0,w1,w3,w4,w127],[w27,w2,w0,w1,w21,w4,w5],[w27,w2,w82,w1,w3,w4,w5],[w27,w2,w1,w20,w21,w4,w5],[w27,w2,w1,w21,w4,w5],[w67,w131,w1,w3,w4,w5],[w67,w131,w1,w3,w4,w5,w8],[w67,w23,w1,w3,w4,w5],[w67,w2,w379,w1,w3,w4,w5],[w67,w2,w1,w20,w3,w4,w8],[w67,w2,w1,w60,w3,w4,w5],[w224,w2,w0,w14,w1,w4,w5],[w26,w12,w13,w1,w4,w5],[w316,w0,w1,w3,w4,w5],[w317,w0,w1,w3,w4,w5],[w130,w2,w0,w13,w1,w4,w5],[w146,w12,w0,w1,w4,w5],[w146,w17,w0,w1,w4,w5],[w101,w0,w14,w1,w4,w5,w16],[w326,w0,w1,w3,w4,w5],[w64,w17,w0,w1,w3,w4,w8],[w64,w17,w0,w1,w19,w4],[w64,w17,w0,w1,w7,w4,w8],[w77,w356,w2,w0,w1,w3,w4],[w149,w0,w1,w3,w4,w5],[w149,w0,w1,w7,w4,w5],[w150,w2,w0,w13,w1,w3,w4],[w65,w0,w1,w3,w439,w4],[w65,w0,w1,w3,w4,w46],[w151,w0,w1,w3,w4,w5],[w151,w0,w1,w3,w4,w5,w46],[w116,w0,w1,w3,w4,w5,w8],[w116,w0,w1,w7,w4,w5],[w23,w0,w13,w1,w3,w4,w5],[w23,w1,w7,w4,w5,w8],[w152,w12,w0,w13,w1,w4,w5],[w152,w13,w30,w1,w3,w4,w5],[w95,w0,w13,w1,w3,w4,w5],[w95,w0,w1,w3,w4,w5,w8],[w95,w0,w1,w7,w4,w5],[w117,w0,w1,w3,w4,w5],[w188,w2,w0,w1,w4,w5,w211],[w12,w32,w0,w13,w1,w4,w5],[w12,w0,w1,w254,w4,w5],[w17,w0,w14,w1,w4,w5],[w17,w0,w68,w1,w3,w4,w5],[w17,w0,w68,w1,w7,w4,w5],[w17,w0,w247,w1,w7,w4,w5],[w17,w0,w1,w20,w4,w5,w8],[w17,w0,w1,w60,w4,w5,w8],[w17,w0,w1,w3,w4,w91,w8],[w17,w0,w1,w19,w21,w4,w5],[w17,w0,w1,w19,w4,w5,w8],[w17,w0,w1,w19,w4,w91],[w17,w0,w1,w19,w4,w8],[w17,w0,w1,w208,w4,w5],[w17,w0,w1,w21,w4,w5],[w17,w0,w1,w21,w4,w5,w8],[w17,w0,w1,w7,w4,w5,w137],[w17,w0,w1,w7,w4,w91,w8],[w17,w68,w1,w7,w4,w5],[w103,w2,w0,w13,w1,w4,w5],[w47,w0,w14,w1,w4,w5],[w47,w0,w14,w1,w4,w5,w16],[w47,w0,w1,w7,w4,w5],[w47,w0,w1,w7,w4,w5,w16],[w48,w0,w14,w1,w4,w5],[w48,w0,w1,w21,w4,w5],[w2,w88,w0,w13,w1,w4,w5],[w2,w202,w0,w1,w4,w5],[w2,w158,w0,w1,w3,w4,w16],[w2,w0,w44,w14,w1,w4],[w2,w0,w44,w13,w1,w4,w5],[w2,w0,w44,w1,w21,w4,w5],[w2,w0,w159,w1,w3,w4,w212],[w2,w0,w80,w13,w1,w3,w5],[w2,w0,w80,w1,w7,w5],[w2,w0,w14,w78,w1,w4],[w2,w0,w14,w78,w1,w4,w5],[w2,w0,w14,w245,w1,w4],[w2,w0,w14,w415,w1,w4,w5],[w2,w0,w14,w1,w4,w5,w137],[w2,w0,w14,w1,w4,w5,w16],[w2,w0,w14,w1,w4,w5,w127],[w2,w0,w14,w1,w4,w111],[w2,w0,w14,w1,w4,w16,w8],[w2,w0,w14,w1,w4,w127],[w2,w0,w14,w1,w4,w8,w22],[w2,w0,w14,w1,w4,w8,w93],[w2,w0,w78,w1,w4,w5],[w2,w0,w78,w1,w4,w5,w16],[w2,w0,w387,w1,w4,w5,w46],[w2,w0,w244,w1,w4,w5,w16],[w2,w0,w13,w160,w1,w4,w5],[w2,w0,w13,w416,w1,w4,w5],[w2,w0,w13,w1,w4,w5,w16],[w2,w0,w13,w1,w4,w5,w46],[w2,w0,w13,w1,w4,w16,w8],[w2,w0,w13,w97,w3,w4,w5],[w2,w0,w245,w1,w4,w5],[w2,w0,w160,w1,w4,w5],[w2,w0,w1,w20,w437,w4,w5],[w2,w0,w1,w19,w4,w5,w16],[w2,w0,w1,w21,w444,w4,w5],[w2,w0,w1,w21,w4,w5,w111],[w2,w0,w1,w21,w4,w5,w16],[w2,w0,w1,w21,w4,w5,w46],[w2,w0,w1,w209,w4,w5,w22],[w2,w0,w97,w7,w4,w5],[w2,w44,w13,w1,w4,w5],[w2,w44,w1,w21,w4,w5],[w2,w159,w51,w1,w3,w4,w8],[w2,w51,w1,w20,w4,w5,w8],[w2,w51,w1,w60,w4,w5,w8],[w2,w51,w1,w21,w4,w5],[w2,w13,w45,w1,w4,w5],[w2,w13,w90,w1,w3,w4],[w2,w13,w82,w1,w3,w4,w5],[w2,w68,w1,w7,w4,w5],[w358,w0,w1,w3,w4,w5],[w201,w0,w1,w3,w4,w5],[w119,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_0 : LevelN true stop_T 6 stop_d_6_0 := levelStep_fast (nl := 113) (nx := stop_x_5) (decHints stop_P 1317 [0x9b1ec59f1ecdc41f,0xf38c392f314f1f0f,0x31318c03028c33e9,0xbec33ec2b112b12b,0x3124bec4b2b2b8ba,0x111e32b13112b12b,0x2b12b3135b8baba3,0x8baba311332b1311,0xec9ec6696045f35b,0x2b62b969634db0c9,0x7334bdb0c98c2b66,0x6c7793c4f12f38c3,0x26c3237233d4fe0f,0x430b50e32211300e,0x4343026c3e4f10f4,0xfc0fd206b70ffcbb,0x122fb8f2e3f6f08c,0x12b135b33a36b131,0xb9b49b8bab2b112b,0x1311f6f08c1fd029,0x12b12b135b33a36b,0x5f1163f308bab2b1,0xb8b38babec31e136,0x5f8bab11d1f91f3a,0x9b3648bab11ececb,0xb160f2bdb0c9b358,0xb93f9b3866558614,0x17b3821df43c6f5,0x5f03bcf0025f62f0,0xf1d6f62f030d6f12,0x3f9b9b59ff0f6b37,0xfc0117f212e9f1e,0x1f7b17b61fd1f15e,0x1df7b17b3417b016,0x6b70ffd1921df1a2,0x1bbf0f9b06bfd40,0x235ffd0fb7bfd021,0xd1f117f340f30f2b,0x7b070f00470fd1f,0x8bab0e3ab8b31e10,0x1f7b91f182fbb371,0xabc80df8bc80df09,0x7f7b4104f17b082f,0xe0df35f218c7b417,0x21df4395f4202422,0x206b0e0331e0df37,0x9f004400bbbb6b9b,0xdd6b6c00f00fc8f3,0x2169f002007b9bdd,0x3930fc070f17f231,0x23f3443070df9b0e,0x1f117bf4f49f3300,0x10f0ffd61f8c101d,0x7b07be6f4034037b,0x1f131007f60f9413,0x27f60f70f420d1fd,0x1009bb90dfec9b9b,0xf5b5baa00d8f55f1,0x20652f80f0042f01,0x9f73f96b9338d0e9,0x2b12be8f8cf4b997,0xe12b112b4b1a1b1,0x30b53002732b1a1b,0x311008bab0e12b00,0x18bab0e12b0035ba,0x3f3931161a1b1310,0xf3443070df3390ff,0x9a9f3383f925f923,0xf005b351f9cf3a11,0xab10e3131320e162,0xb9f8b0e32e13318b,0x11347f4b0e32df8f,0xa1baa7b2b130e13,0x2b1311311b1b3001,0x1b1b300100ea1b7b,0xb1b1b17baa1120f1,0x1b63f0e10ea1b7b7,0x1e131313163f111b,0x331070e38bab33,0x7f9400113396facf,0x31322734b37f57f4,0xf377bb334b583322,0x1077375f4cf81fa3,0xbab551100136b2b4,0xa36b441e1440b4b8,0xab338b8bab115b33,0x146b311f3f40403,0xf911336b3349b313,0x70df95cf72faae6,0xd6fbb923f92b5b5b,0xfa6ff82df1e39900,0x23f6b6c070df070d,0x5b8babaa1e10023f,0xbaa331e10011445b,0xcf049b3445b5b8ba,0x3006b390107b40b,0xb5f3390f33b6f67f,0x2fd1f91f1e1234b4,0xabab0e8bab1161f8,0xd1f85f8bab110011,0x4f4411d1f7bd1f0,0x1e1ab338b8bab113,0xf9b32733448bab33,0xe32231e18c16cfc9,0x12438c365f583852,0x582231e1227345f0,0x241f3dc92f89f1e1,0x1f331e12150e8552,0x1201211583853224,0x8bab113ec4422120,0xec0e270f82f0b335,0xf0b0b558bab1130e,0xc6f070f77f270f04,0x9fe9f9b399f1295f,0xf012012e3f158225,0xf494d9f32f339b71,0x4fd91fecccf86fb2,0x12273fd0f6f4b490,0xf4e39b3358229b33,0x43319b85f9b09f87,0x7f4b119b9bf0f10,0x2231e160f27f160f,0xdf97f8c1e32b3358,0x2246b6b5831e1f52,0xe957f5b5b8babaa,0x339062dff9f0e92b,0x5f7cf0afb3f3776b,0x19fa7f003374013a,0x62b6db0c2b67b933,0x329fb7f7b33962b6,0x33d3fc5f7b3393]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6_1:=[[w119,w0,w1,w7,w4,w5],[w53,w0,w80,w1,w3,w5],[w53,w0,w97,w3,w4,w5],[w53,w13,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6_1 : LevelN true stop_T 6 stop_d_6_1 := levelStep_fast (nl := 113) (nx := stop_x_5) (decHints stop_P 35 [0xe305f11f37b03009,0xfff0dfa21df334b1,0xff0df921df334b93,0x5fc3f36b339ff0df,0x773aa2df15fd]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_d_6 : List (List Nat) := (stop_d_6_0 ++ stop_d_6_1)
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := (LevelN_append stop_l_6_0 stop_l_6_1)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_6 : 260 = stop_d_6.length := by decide +kernel
def stop_d_7_0:=[[w138,w85,w2,w0,w1,w3,w4,w5],[w138,w10,w23,w0,w1,w3,w4,w5],[w42,w55,w2,w0,w1,w7,w4,w5],[w42,w15,w2,w0,w1,w4,w5],[w42,w85,w2,w0,w1,w4,w5],[w42,w6,w10,w2,w0,w1,w4,w5],[w42,w6,w2,w0,w1,w4,w5,w8],[w42,w10,w2,w0,w1,w3,w4,w5],[w42,w27,w2,w0,w1,w3,w4,w5],[w42,w2,w0,w14,w1,w4],[w42,w2,w0,w14,w1,w4,w5],[w42,w2,w0,w1,w21,w4,w5],[w42,w2,w0,w1,w7,w4,w5],[w42,w2,w0,w1,w7,w4,w5,w8],[w99,w15,w2,w0,w1,w4,w5],[w99,w26,w0,w1,w3,w4,w5],[w99,w57,w0,w1,w3,w4,w5],[w99,w2,w0,w1,w7,w4,w5],[w167,w17,w0,w1,w7,w4,w5],[w167,w2,w0,w1,w7,w4,w5],[w41,w15,w57,w0,w1,w3,w4],[w41,w27,w2,w0,w1,w3,w4,w5],[w41,w180,w0,w1,w3,w4,w5],[w41,w57,w0,w1,w3,w4,w22],[w41,w183,w0,w1,w3,w4,w5],[w41,w65,w0,w1,w3,w4],[w41,w65,w0,w1,w3,w4,w5],[w41,w17,w0,w1,w7,w4,w5],[w41,w32,w0,w1,w7,w4,w5],[w41,w2,w0,w13,w1,w3,w4,w5],[w41,w200,w0,w1,w3,w4,w5],[w76,w25,w15,w2,w0,w1,w4],[w76,w10,w23,w1,w3,w4,w5],[w76,w27,w2,w1,w3,w4,w5],[w76,w48,w0,w1,w3,w4,w5],[w76,w2,w44,w1,w3,w4,w5],[w139,w2,w0,w51,w1,w3,w4,w5],[w139,w2,w0,w1,w3,w4,w5],[w213,w2,w0,w1,w3,w4,w5],[w140,w15,w2,w0,w1,w3,w4],[w140,w32,w0,w1,w3,w4,w5],[w140,w2,w0,w1,w3,w4,w22],[w25,w15,w57,w2,w0,w1,w4],[w25,w15,w2,w54,w0,w1,w4],[w25,w15,w2,w0,w1,w4,w92],[w25,w100,w2,w0,w1,w4,w5],[w25,w6,w10,w2,w0,w1,w4,w5],[w25,w6,w2,w0,w1,w4,w5,w8],[w25,w179,w0,w1,w3,w4,w5],[w25,w2,w54,w1,w3,w4,w8],[w25,w2,w0,w14,w1,w4],[w25,w2,w0,w14,w1,w4,w5],[w25,w2,w0,w13,w1,w4,w5],[w25,w2,w0,w1,w19,w4,w5],[w25,w2,w0,w1,w442,w4,w5],[w25,w2,w0,w1,w21,w4,w5],[w25,w2,w0,w1,w7,w4,w5,w8],[w25,w118,w0,w1,w3,w4,w5],[w25,w53,w0,w1,w3,w4,w5],[w55,w6,w2,w0,w1,w4,w5],[w55,w10,w2,w0,w1,w3,w4],[w55,w10,w2,w0,w1,w7,w4],[w55,w2,w0,w1,w20,w4,w5],[w55,w2,w0,w1,w3,w4,w8],[w55,w2,w0,w1,w19,w4,w5],[w55,w2,w0,w1,w7,w4,w5,w8],[w55,w2,w0,w1,w7,w4,w8],[w265,w2,w0,w1,w7,w4,w5],[w73,w6,w10,w2,w0,w1,w4,w5],[w73,w6,w2,w0,w14,w1,w4,w5],[w73,w23,w0,w1,w3,w4,w5],[w73,w2,w88,w0,w1,w4,w5],[w73,w53,w0,w1,w3,w4,w5],[w168,w65,w2,w0,w1,w3,w4],[w28,w2,w0,w14,w1,w4,w5],[w28,w2,w0,w1,w20,w4,w5,w8],[w28,w2,w0,w1,w60,w4,w5,w8],[w28,w2,w0,w1,w21,w4,w5],[w267,w2,w0,w1,w3,w4,w5,w8],[w128,w26,w0,w1,w3,w4,w5],[w128,w57,w0,w1,w3,w4,w5],[w128,w2,w0,w1,w3,w4,w5,w8],[w128,w2,w0,w1,w7,w4,w5],[w141,w2,w0,w1,w20,w4,w5,w22],[w215,w2,w0,w1,w20,w4,w5],[w270,w2,w0,w82,w1,w3,w4,w5],[w271,w2,w0,w1,w3,w4,w5],[w15,w74,w2,w0,w1,w4,w5],[w15,w6,w10,w2,w0,w1,w4,w5],[w15,w6,w2,w0,w14,w1,w4,w5],[w15,w6,w2,w0,w1,w4,w5,w16],[w15,w6,w2,w0,w1,w4,w5,w8],[w15,w129,w2,w0,w1,w4,w5],[w15,w26,w12,w0,w1,w4,w5],[w15,w130,w2,w0,w1,w4,w5],[w15,w57,w12,w0,w1,w4,w5],[w15,w37,w2,w0,w1,w4,w5],[w15,w65,w2,w0,w1,w3,w4],[w15,w49,w12,w0,w1,w4,w5],[w15,w23,w0,w1,w3,w4,w5],[w15,w24,w2,w0,w1,w4,w5],[w15,w12,w32,w0,w1,w4,w5],[w15,w12,w2,w0,w1,w4,w5,w8],[w15,w236,w2,w0,w1,w4,w5],[w15,w103,w2,w0,w1,w4,w5],[w15,w192,w0,w1,w3,w4,w5],[w15,w2,w87,w0,w1,w4,w5],[w15,w2,w88,w0,w1,w4,w5],[w15,w2,w0,w44,w1,w4,w5],[w15,w2,w0,w79,w1,w4,w5],[w15,w2,w0,w45,w1,w4,w5],[w15,w2,w0,w90,w1,w3,w4],[w15,w2,w0,w82,w1,w3,w4,w5],[w15,w2,w0,w1,w135,w4,w5],[w15,w2,w0,w1,w123,w4,w5],[w15,w2,w0,w1,w3,w4,w5,w98],[w15,w2,w0,w1,w3,w4,w98],[w15,w2,w0,w1,w4,w5,w16],[w15,w2,w0,w1,w4,w5,w46],[w15,w118,w0,w1,w3,w4,w5],[w15,w53,w0,w1,w3,w4,w5],[w216,w2,w0,w1,w3,w4,w5,w98],[w216,w2,w0,w1,w3,w4,w98],[w85,w6,w2,w0,w1,w4,w5,w8],[w85,w12,w2,w0,w1,w4,w5,w8],[w85,w104,w2,w0,w1,w3,w4,w5],[w275,w2,w0,w1,w3,w4,w5],[w170,w2,w0,w1,w20,w3,w4,w5],[w170,w2,w0,w1,w3,w4,w5],[w170,w2,w0,w1,w3,w4,w5,w8],[w100,w2,w0,w1,w20,w4,w5],[w100,w2,w0,w1,w4,w5],[w173,w2,w0,w3,w4,w5,w8],[w292,w2,w0,w1,w3,w4,w5],[w293,w2,w0,w1,w3,w4,w5],[w74,w17,w0,w1,w7,w4,w5],[w74,w2,w0,w14,w1,w4,w5],[w221,w2,w0,w13,w1,w3,w4,w5],[w295,w27,w2,w0,w1,w3,w4,w5],[w62,w6,w10,w2,w0,w1,w4,w5],[w62,w6,w2,w0,w1,w4,w5,w8],[w62,w2,w0,w44,w1,w4,w5],[w62,w2,w0,w13,w1,w3,w4,w5],[w62,w2,w0,w1,w3,w4,w5,w8],[w62,w2,w0,w1,w124,w4,w5],[w62,w2,w0,w1,w7,w4,w5],[w62,w2,w0,w1,w4,w5,w16],[w62,w2,w0,w1,w4,w5,w22],[w62,w53,w0,w1,w3,w4,w5],[w6,w10,w27,w2,w0,w1,w4,w5],[w6,w10,w23,w0,w1,w3,w4,w5],[w6,w10,w23,w0,w1,w4,w5],[w6,w10,w2,w88,w0,w1,w4,w5],[w6,w10,w2,w0,w14,w1,w3,w4],[w6,w10,w2,w0,w14,w1,w4],[w6,w10,w2,w0,w14,w1,w4,w5],[w6,w10,w2,w0,w1,w20,w4,w5],[w6,w10,w2,w0,w1,w3,w4,w16],[w6,w10,w2,w0,w1,w124,w4,w5],[w6,w10,w2,w0,w1,w4,w5,w16],[w6,w10,w2,w0,w1,w4,w5,w22],[w6,w10,w2,w0,w1,w4,w16],[w6,w10,w2,w1,w3,w4,w5,w8],[w6,w10,w2,w1,w7,w4,w5],[w6,w10,w2,w1,w4,w5,w8],[w6,w27,w2,w0,w1,w4,w5],[w6,w27,w2,w0,w1,w4,w5,w16],[w6,w224,w2,w0,w1,w4,w5],[w6,w101,w0,w1,w3,w4,w5,w16],[w6,w101,w0,w1,w4,w5,w16],[w6,w77,w2,w0,w1,w4,w5],[w6,w150,w2,w0,w1,w4,w5],[w6,w23,w0,w1,w4,w5],[w6,w95,w0,w1,w4,w5],[w6,w17,w0,w1,w4,w5],[w6,w47,w0,w1,w4,w5],[w6,w47,w0,w1,w4,w5,w16],[w6,w48,w0,w1,w4,w5],[w6,w2,w0,w44,w1,w4,w5],[w6,w2,w0,w80,w1,w5],[w6,w2,w0,w14,w13,w1,w4,w5],[w6,w2,w0,w14,w1,w3,w4,w8],[w6,w2,w0,w14,w1,w7,w4,w5],[w6,w2,w0,w14,w1,w4,w5],[w6,w2,w0,w14,w1,w4,w5,w16],[w6,w2,w0,w14,w1,w4,w5,w8],[w6,w2,w0,w14,w1,w4,w5,w22],[w6,w2,w0,w14,w1,w4,w8],[w6,w2,w0,w244,w1,w4,w5],[w6,w2,w0,w13,w1,w4,w5],[w6,w2,w0,w13,w1,w4,w5,w8],[w6,w2,w0,w246,w1,w4,w5],[w6,w2,w0,w1,w20,w4,w5,w8],[w6,w2,w0,w1,w60,w4,w5,w8],[w6,w2,w0,w1,w3,w4,w16,w8],[w6,w2,w0,w1,w125,w4,w5],[w6,w2,w0,w1,w19,w4,w5],[w6,w2,w0,w1,w21,w4,w5],[w6,w2,w0,w1,w7,w4,w5,w16],[w6,w2,w0,w1,w4,w5,w111],[w6,w2,w0,w1,w4,w5,w137],[w6,w2,w0,w1,w4,w5,w16],[w6,w2,w0,w1,w4,w5,w16,w8],[w6,w2,w0,w1,w4,w5,w16,w22],[w6,w2,w0,w1,w4,w5,w16,w93],[w6,w2,w0,w1,w4,w5,w127],[w6,w2,w0,w1,w4,w5,w46],[w6,w2,w0,w1,w4,w5,w8,w22],[w6,w2,w0,w1,w4,w5,w8,w93],[w6,w2,w0,w1,w4,w16,w8],[w6,w2,w0,w97,w4,w5],[w6,w2,w44,w1,w4,w5],[w6,w2,w14,w1,w7,w4,w5],[w6,w2,w45,w1,w4,w5],[w6,w2,w82,w1,w4,w5],[w6,w2,w1,w21,w4,w5],[w6,w2,w1,w7,w4,w5,w16],[w6,w2,w1,w7,w4,w5,w8],[w129,w2,w0,w14,w1,w4,w5],[w129,w2,w0,w1,w4,w5,w22],[w177,w2,w0,w51,w1,w3,w4,w5],[w177,w2,w0,w1,w3,w4,w5],[w10,w27,w2,w0,w1,w3,w4,w5],[w10,w67,w2,w1,w3,w4,w5],[w10,w77,w2,w0,w1,w3,w4],[w10,w65,w23,w0,w1,w3,w4],[w10,w23,w0,w1,w3,w4,w5],[w10,w23,w0,w1,w3,w4,w5,w8],[w10,w23,w0,w1,w7,w4,w5],[w10,w23,w1,w3,w4,w5,w8],[w10,w95,w0,w1,w3,w4,w5],[w10,w17,w0,w1,w3,w4,w5],[w10,w17,w0,w1,w7,w4,w5],[w10,w239,w0,w1,w3,w4,w5],[w10,w104,w2,w1,w3,w4,w5,w8],[w10,w48,w0,w1,w3,w4,w5],[w10,w2,w0,w80,w1,w3,w5],[w10,w2,w0,w14,w1,w3,w4],[w10,w2,w0,w13,w1,w3,w4,w5],[w10,w2,w0,w1,w60,w3,w4,w5],[w10,w2,w0,w1,w3,w125,w4],[w10,w2,w0,w1,w3,w19,w4],[w10,w2,w0,w1,w3,w21,w4,w5],[w10,w2,w0,w1,w3,w4,w5,w16],[w10,w2,w0,w1,w3,w4,w111],[w10,w2,w0,w1,w3,w4,w16],[w10,w2,w0,w1,w3,w4,w46],[w10,w2,w0,w1,w19,w7,w4],[w10,w2,w0,w97,w3,w4,w5],[w10,w2,w13,w1,w3,w4,w5],[w10,w2,w82,w1,w3,w4,w5],[w10,w2,w1,w60,w3,w4,w5,w8],[w10,w2,w1,w3,w21,w4,w5],[w10,w2,w1,w7,w4,w5,w8],[w10,w53,w1,w3,w4,w5,w8],[w307,w2,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_0 : LevelN true stop_T 7 stop_d_7_0 := levelStep_fast (nl := 260) (nx := stop_x_6) (decHints stop_P 6372 [0x326c52f3e06b46bb,0x5321261f9b29b3dc,0x68c11229bfc62822,0x649f6fd9b6866558,0x6229bfc660c66db3,0x9b27b34db0c68cec,0x10f47ba5f1fbc4f3,0x39b21fb7b4fbfc2,0x2212e29b29b2c7f3,0x2522d03df22703df,0x12f8ce4f8cde185e,0xe5851e81e51e81e5,0x913dfe03df232121,0xc9bfc1e106f28225,0x82e5822c4f8c10f8,0x225e23df0bf2121e,0xe0f22113bf28209b,0x23210029bdc58d4f,0xe17b282829b2525,0x47b39bdc5833229b,0xb12f0f4b29b260f3,0x1224b41f62822522,0x655864b22f60e14b,0xb1e1a12b4af2b186,0xa1b12b3312b11911,0xe1a12b3d2df314b1,0x1b361311fb3611b1,0xb0126322f60e136a,0x9282822b25252022,0x4b4b5822312b12b1,0x2b1eb12b1012b011,0xb12b1912b12b1f5f,0x8babaa11b8f30e12,0x1022b0112b2b5b5b,0xb1910b1812b13b15,0x2b2b8bab11312b12,0x122f0e14b14b7171,0x5b7167a76b114b0e,0x2318bab1313176b7,0xb7b1010eb2df4010,0xb11b2e1a1a13e062,0xe12b12b31a1b5e01,0x613117b3060012b3,0x3e065b61a68bab7b,0xb9e01b11b2e1a1a1,0x1a116e061b11a6a1,0xb71e1a7a71e01bbe,0x1ea1ba1e1be01b71,0xbae01b1e1a2e01e1,0x171b1b71e17aa7a1,0x1eb12b11e00e140e,0x2b12b1f5f2b11441,0xabaa1020f30e13e0,0x12b2e02b2b5b5b8b,0xab10e0311e02b131,0x441f4b04b04b4b8b,0xb2e0104b2b6b014b,0x4b851df33c31df4,0xe46851dfc31df7e,0xb670e632f966c66,0x6db668c6ec66c668,0x2df70db0c6c8c0c6,0x737561df0072e07c,0xdf8e1df1e0661df7,0x660e466db6636b22,0xb0c67b006c7b660c,0x33df96160c66db6d,0xe4615b6a63611667,0x7b7b665b61b61160,0xc66db6db0c67b66,0x1e3662266231e6,0xf6c047101066db0c,0x1160e06163f67b73,0x644603b6560110,0xc7b67b7b660b686,0x60e06160c66db6db,0x60e0623b65602201,0x2b662bfb660b6862,0x69662b6db0c2b6fb,0x26264b994b62b83f,0x96b1c9669db96b00,0x2dfcc1dfdb96b1e,0xe04b6116a2e091cf,0xe64b4b64b6db0c7,0x600697b020022662,0xc69db6db0c7b67b9,0x3131122f11717160,0x78c7167ec1722311,0x738bab911919780b,0xdf931df38c37334b,0x786f8c7272723551,0xf931df780b766797,0x112b12b1e191551d,0x6190e19ec460e12b,0x12428660b8bab68c,0x4232323232323212,0x6635863111e293f3,0xa5f01fb74237b03,0x130fb42b3f0240,0x3313130e13131013,0xb330e138b8bab131,0x6db0c60e3007636a,0xf2e2703df2212e26,0xf7de185e2522f03d,0x757571e81e578ca3,0xdf7223121e585878,0xf7441e1723223323,0x8877557582278cb3,0xf803df3df2df41f7,0x3dfd13df33fcd23d,0xf9e0df9e0df3fc42,0xc4b4b447f0df7f0d,0x3f78c86f78c44ece,0x7f0df9e0df28c22a,0xf044531df3dc334b,0x1df7c3f22443151d,0xdd744700f151df53,0x8224232042232312,0x22e23df0bf212445,0x2119b280e209b225,0xc3f0240034458772,0x62b6062b02b00642,0xb2b662b62b64b63b,0xf69662b6db0c2b6f,0xc0fb303002b62b32,0x3e51df773141df35,0x141dffb332b0e37c,0x3733733a0dfe51df,0x1001230e032b21df,0x80b3b553b030e230,0x8f3c8ff4f31e40b8,0x1d1df3fbfb32b2bd,0xfb80dfb80df412df,0xe31e033d80dfd80d,0xb31c3443433db661,0x300336f0df8e0dff,0x4338e0df9b2e3030,0xdf3fb336f0df3443,0x446322116f0df8e0,0x6db0c36352f44360,0x40660660e0630e43,0xdb6db0c63fb9b004,0xf3dc332b60c46446,0xf4433f0df0445e0d,0xf0df5e0df342f352,0x3f0df30e435e0df3,0x452f9b42f3324003,0x4409b42f0330e0,0xdf339bfb9b9bfbfb,0xdf6e0df4f0df6e0,0xf4f0df49b44e8f6e,0x3b151012b0114f0d,0xb140010b1812b001,0x5b8babaa11312b12,0xf9b4bb81f9cf025b,0x16be5f9b51f6b96,0xb7f8f6b412f6c87f,0xb7a71e2df78e2df4,0x4b34b775b71b7375,0x541df376b7751f37,0x3261df261df541df,0xb77faf7503df32e7,0xdf441df39b374b34,0xdf441df8c7443161,0xf7d33df6b7197161,0xdf77c7375c7fe0d,0xffe0df36b33977df,0x73df0dfdf0dffe0d,0x76b00e10e070e17,0x1175b71b7173b7a7,0xf52df0e14b14b117,0x2318bab13134b0e1,0x310b1150103016b2,0x36b44110011413df,0xb3358bab220b335,0x133df6b3166033df,0x11233dfbb1224166,0x3df0b0e1723df115,0xbab553322000e182,0x19b004b440b0b8,0xe1a14b4b1bb1bb9b,0x82214b2aa11001b1,0x1a14b71a1b12b778,0x822a7bb701011b1e,0x17aa1b137bb13117,0xb0019b004b1b7113,0x151012b0224b1bb4,0x40010b1812b0013b,0x8bab5522312b12b1,0x19f1523df49b0b0b,0x44380245322117cf,0x201834423558229f,0xb553b01102002141,0x140044b880b20024,0xbab12b12b4b14b0e,0x2fab4b112b14b8b8,0x10e288556b6b002b,0x556b16b126822592,0x3f24081f200450e8,0x12202262024f16bd,0x1276b246bb9b6b,0xe287875757076b01,0x9494582432232410,0x9aa99cc2df6b0e94,0x9330b9551199115b,0xb99461df741df96b,0xf1127461df741df4,0x232232310e27fc2d,0x5758ec7118115224,0x5b33a36b93010478,0xb9110b3356b39311,0x6b22f616191cdb96,0xf338b932df6f1df3,0x6b6b0100128de80d,0x2252410e21e81e50,0x150e855811522628,0xb00e10e071120e02,0x5b71b7173b7a7076,0x5f0e14b14b217217,0x318bab13134b0e11,0x5baa6b6b18d41411,0x10b11590e141e15b,0xb118b116b115f30e,0x8b0eab8b8b1c6fa,0x5b7a7071e2df0011,0x6b7133e15b71b717,0xb1171318b78bab13,0xb6b1006b10e06b7a,0xb115141e20b0b556,0xb11516b1135f610,0x1138bab0b0b5516b,0xe15b33a3ae2df040,0x1612b112b12b1141,0xab6b3310b1156b0e,0x16b266bb3ab8b38b,0x10e2877576b00279,0x1358911524322323,0x51d6f1e23df2df13,0xb11514b114410b11,0x80b38babec311614,0xbaa3b06b6b010013,0x6b1e15b1b1b5b163,0xe161ab18bab18b1,0x9891e5096b029100,0x6922524911510e28,0xe27faf323df27582,0xc722423223230e10,0x3df803df37857588,0x312233423df1e3d2,0x368c632232b3125f,0xdfae1df4434330b5,0x52996b00380b3d22,0x2252991129122895,0x33df6b9005822629,0x916b1220b9553e93,0x990b552292b91491,0x9f1df6b1df83f696,0xe0277433df6b700,0x6b3397bf73776bf2,0xff21dff21df32772,0x533df3b41dfb41d,0x6b010017241bb004,0xe10e21e8261e506b,0x2820e58256b6b240,0xe5096b0100188226,0x31e1291228989261,0x62920e58254b6b29,0xb010012416118822,0x1b5b163baa3b06b6,0xbab18b16b1e15b1b,0x1e26c16f1262ab18,0x44d3f66162f60e10,0x2260b60b5656db0c,0x619c6f01e29023df,0xc05f64b66146161,0x92260b64b5656db,0x9663b9db9096b090,0xb6b6b2e94b91c9cb,0xdf451df831dfdb94,0xb32f696991c4b831,0xdf6b709007451df4,0x5c70f0df70077d33,0x33977ef0df77c737,0xdf0f0df0f0df36b,0x100173773ef0dfef,0xb06b6b0100114162,0x15b1b1b5b163baa3,0x1ab18bab18b16b1e,0xb0e626b64629b116,0xb39f4102001945f6,0x3b0bb4b0200245f6,0x880b2004b0214b55,0x12b70e14b120024b,0x2240162b18bab12b,0x3b553b0440100167,0x20b880b006b4460,0xd1dfdbdb771e6b20,0x1c1ca0fa0f812df5,0x6676b200b0fb0f66,0x12e2382453b6f311,0x58255227cfe6f221,0x62df14b31428282,0x30b309f5cf423df3,0xb14b122443830b35,0xb71614b1814b1514,0xb76670b880b0b550,0x67b02df5858c1df0,0x6eb6650cdb766776,0xdf07f9b966a2b1df,0x4645650e630e6821,0x70e071660c660c46,0x8704403b7576b711,0xb1dfc2f36b3770b7,0xb010013d2faf1df7,0x2878702205757076,0x1010022325823232,0xf1ab1ab10e0eb18b,0xb17f12e01031af2d,0xbabaa055fab01008,0x2b212b2f70f5b5b8,0x113df28225013df2,0x6b1e16b0016b10e2,0x9880e582288552e,0xb901b2f6b127f46b,0x5fa9f04b2fb2f117,0x80f6b65fcb3bacf7,0xaf11f77f01bb01f2,0x379f346bccfcb3b0,0x32e23df0bf0e2bb2,0x2231e1703df32e20,0xe2df6b580e3850e3,0x2cfafeb223df09b5,0xdbaaf022373b03df,0xe7237346b1ccb3b,0x111e7503df30e79b,0x432df1f1df5380f3,0x7e2df120e01e230b,0x3b522c23df5229b2,0x2c03df822cb82232,0xe385850e32231e13,0xdf206f2e23bf0e20,0x9f69f1e1913dfa13,0xe2880e5880f301f7,0xe1323df3272e29b2,0xb72238535880f331,0xee0df77bb78e2df4,0xc77375c5c77c33df,0x7b33dfcf0df777c7,0xfee0df377bb334b7,0x73cf0dfcf0dfee0d,0xcf7b2da2df3480f7,0xcf713af107b390fb,0xbcf13151f04f107d,0xf0e089f99f0351f1,0xc80df5d8b8b5d0e3,0xa0df1e0c80dfabab,0xdf00e3f0a51df003,0x41fb7072a51dfa51,0xda2df2322017b223,0x2af7b336b6b2c4f2,0xf780df580df580df,0xb71f1189f6b1780d,0xf0e00b0b55020206,0xf40f6b6b30f6b057,0x2af2e5f780df580d,0x71f081f02416bc4f,0x4021bb4b2df0246b,0x7f3f0221722075f0,0x1f36c23204f7b74,0xb72f037ffb17b2af,0xb047ffb17b742037,0xb7bf3f96f201f237,0xb72f1199f7b12af6,0xb9fe9ffb0b0b557,0xf040f7b7b30f07b0,0x51dfd31df7b0f82d,0x243423009b077669,0x1032e00e3f3f0043,0xb38322344323b353,0x2d1df30f30e03000,0x9b90f2e340f512df,0xe3f1e081f371f72f,0x30fb12df8d1df5e0,0xf2e40040f40f30f,0x3b553b441001e5f8,0xb7b30f02200b880b,0xdfce1df7b90f40f7,0x7f027be5f6c6cf22,0x4f242427b482f7b6,0x1e81e5044010012,0x5f14b1150e855022,0xf17b85f6b07b0118,0xb2d2df6b2d2df169,0xdf7b07b07b7b1e17,0x8b5d8b8b132dfee1,0xdfab0ee80df8b5d,0x822532202011abe8,0x81e506b6b0100122,0x586b6b118115221e,0xb11a30e10202880e,0xbbbb022100bb2115,0xb110b880b3b553b0,0xbbb11bb1ab118b1b,0x101e1abab0e8babb,0xb00fe05e11e0be10,0xdf3e21eab5e8bab8,0xb1e81e5de1be27e2,0xe85e585a9fbb77fb,0xe15b5e1a11014e01,0x9e10e0100ce2df2,0xeb8b8beb8babeb9e,0xeaf3e11eab8beb8b,0xb1e8b00fe118fae1,0xb8b37f7bc9f7b1ea,0x1103df11eab5e8ba,0xb2e118fdaf1daf0e,0xf7b14f7bb9fd9f07,0x45e13eab4e8bab67,0xbeb00fe1203dfae1,0x7b95f7b1eabeb8b8,0xb8b8beb8babeb47f,0x302321eab8beb8be,0x104e1703df32e20,0xba5f31e81e5220fb,0xe25804401e81e53f,0x8de1be2c03df2212,0xdfccf2e0df1e51e,0x1e51e81e58565f2e,0xb057f46be4f316f3,0x1227b22b5f022626,0x7f04403b5f40406b,0x822506f23212c8f8,0x401101010e206f2,0xe58221e81e56b6b4,0xf28f3226b1223880,0x22bb71f6b9b02310,0x7b6bb5f6b6b206b1,0x23cf3cf1cf1cf28f,0x11006b6b210f238f,0x8cf71f6bf8f006b0,0x120b0b553cf1cfbb,0x12c13df82254242,0x20021e81e5404001,0xdfce0df2e46b6b58,0x16faf0dfaf0dfce0,0x1f6b4401016b6bfc,0x20b880b3b553b8,0x3df9baf0dfce0df2,0x206b81f6b9bfc412,0x101228225202032,0x1e81e50e6b06b011,0xb11f2460880e5822,0x26b4bb11f26606bb,0x2021a410220d5f02,0xbb0110202115b10,0xe8bab53b53b0ebb,0xbbbbabab110b880b,0xbb027e0df7e0df44,0xf5f0df5f0df0dc20,0x10187fdc623df97,0xb2bb02a7f20bb00f,0xbbbbbc5fb7fbbddb,0xf5f0df7e0df53b53,0xddd440b880b00f00,0xe209b02259b212d,0x1e50102e1223bf28,0x575fbb11fbb1e822,0xb132240041e8581e,0x97f4040f3fd5f017,0x3df30e1414040f4f,0xb020211030201241,0xb0e8babfb0fb0fbf,0x180b80babab53b53,0x20113df0e27b0e21,0xb0e17b1113df2020,0xb07b00e7b0100e17,0xe27b0e23e84e587,0x7b0102e106f206f,0x23e84e5840407b7b,0xb0c9f16f228f79f2,0x13df702490f072f7,0x14f16f3027b17b1c,0xb50b43f82df7b17b,0xf1bf0e1fb10f4f80,0x2110fb02012613d,0x8babfb0fb0fbfb02,0xb80babab53b53b0e,0x204b0e290e21180,0x7b0e17b1b13df202,0x7b07b00e7b0100e1,0x5f422bf223e84e58,0x338f204090f07b09,0x7f3b90f37b092f4,0xf6b7bd5f2fbcbf9f,0x7b7b123df279f228,0xf007b01107b00d9f,0x32dfde1df72f7b82,0x12e2020020b0b550,0x1e5de1be2c23df22,0x1e0df0af1e0df1e8,0x203e21e85e585acf,0x359e191f2e1be202,0x5531e5852e383835,0x1012232323238833,0x3830440535311310,0xe022e081e3558228,0x1e51e01ae0109e23,0x85e58592b92b9898,0xb00fe002fe11e01e,0x8bab8b1e01eab1e8,0x2203e212e21eab5e,0xe85e582e5de17e20,0x121e89bbb11fa7f1,0x2e16c13230e27b2,0x406c6c4e58085f01,0x5fd5f31e0223e840,0xf7e09b49b424323b,0xb53b53b912df6d1d,0x211f29b9bc5fb7f9,0x3120080b80b9b424,0x1010e2723223722,0x87575776b706b011,0x271e248775582287,0xb03037b030102e17,0x2833883533535587,0x263f7bb30169b102,0x23b7579b72270e07,0x377bb3770b787200,0xd2f122dfed1dfc2f,0x7b0480f63af7b23,0xb7db77c2df074e03,0xdf0e01c7cb737373,0xa22df7e1df3e0ea2,0x2756b71177102020,0xf30f4b0770e00b72,0xfb1dfc2f36b34b40,0xa7072e03d2f202df,0xe05b71b717315b7,0x1df33641df4b2e07,0x361df641df004b36,0xb717315b7a7070e0,0xd0d0074e05b71,0x38b39af033e0e3f3,0x33002d3ab1e315d,0x51df631df003030e,0x3e0cd7737bd00332,0xb0100351df731df7,0x20b757aaf7010704,0x9f374b770b787273,0x532df2f1df7bb77a,0xa3031133933df931,0xb31b3144341135b3,0x2f30030e032b1e05,0xe3d2f051df431dfc,0x38af133a33df9310,0x334434113eb38b30,0x303032b1e02d3ab,0xf051df431dfc2f30,0x70901331af0e3d2,0xb714415b7a79b701,0xb779cf374b775b71,0x732df4f1dfc2f376,0x1334bf9312e03d2f,0x144341135b3a3661,0x347f332b335b31b3,0x33632df3f1df67b6,0x1c71177b33df4b71,0x7727320b7570b787,0xe0df7765f374b34b,0x711771f6f0e0df72,0xb72277275020206b,0x3776b3707034b000,0xf780df580df580df,0x42041e2df6b3780d,0x1bb0706b781f3faf,0xa9b71771729b0402,0x300335b701010447,0xf4e1dfc2f37070bb,0xf9b0e73d2f722d,0x34bdd70404074477,0xf480df37070bb300,0x680df77680df480d,0xb775f340229b1bb3,0xecffb6c217b070b,0x13310d3f4b2df063,0x335b3443433a661,0x222dffd1df00fb30,0x1f556611dcf7b133,0x3dffb0b0b296f20,0xf007b7b07b00fcf6,0xb1d3f7b951dfd31d,0xb24b24b5566112b2,0x3002b2b7b2b2b0b0,0xcf1df9b1df007b2b,0x3480df9b0e34b2b,0x680df334430404,0x33bb3030331af32b,0x3680df480df480df,0xc33df4b713680df3,0x27320b757db71177,0xcf374b34b770b787,0xdf0e0df71e0df77a,0x400477d33df970e0,0xb77b0f774477a0f0,0xf306b0781f374b34,0xdf061df341df341d,0xe0113e0700773061,0x17712402df1c1df5,0xb34b770200227721,0x1dfe31dfe31df374,0xe73b51dfd4f3b5,0x32e0339af030e0bb,0x1e3a12df7d1df0e0,0xdf9d1df6e0370700,0x3661130e03100c12,0xb38320030233b35,0xdf0e1df66fb30110,0x33322]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7_1:=[[w70,w12,w2,w0,w1,w3,w4,w5],[w70,w2,w0,w1,w3,w4,w5],[w70,w2,w0,w1,w3,w4,w5,w46],[w27,w233,w2,w0,w1,w3,w4,w5],[w27,w32,w2,w0,w1,w3,w4,w5],[w27,w2,w0,w1,w20,w4,w5],[w27,w2,w0,w1,w3,w4,w5,w16],[w27,w2,w0,w1,w3,w4,w5,w8],[w27,w2,w1,w3,w4,w5,w8],[w67,w2,w1,w3,w4,w5],[w67,w2,w1,w3,w4,w5,w8],[w308,w2,w0,w1,w3,w4,w5],[w310,w2,w0,w1,w3,w4,w5],[w26,w12,w0,w1,w20,w4,w5],[w26,w154,w0,w1,w3,w4,w5],[w26,w48,w0,w1,w3,w4,w5],[w26,w2,w13,w1,w3,w4,w5],[w26,w0,w1,w109,w3,w4,w5],[w26,w0,w1,w3,w4,w5,w46],[w315,w48,w0,w1,w3,w4,w5],[w179,w0,w44,w1,w3,w4,w5],[w180,w32,w0,w1,w3,w4,w5],[w180,w0,w1,w3,w4,w5],[w318,w2,w0,w1,w3,w4,w5],[w226,w2,w87,w0,w1,w4,w5],[w226,w2,w0,w1,w3,w4,w5],[w322,w2,w0,w1,w3,w4,w5],[w228,w2,w0,w1,w3,w4,w5,w8],[w130,w2,w0,w1,w3,w4,w5,w8],[w130,w2,w0,w1,w7,w4,w5],[w146,w2,w0,w1,w3,w4,w5],[w146,w2,w0,w1,w7,w4,w5],[w57,w12,w0,w1,w20,w4,w5],[w57,w154,w0,w1,w3,w4,w5],[w57,w48,w0,w1,w3,w4,w5],[w57,w0,w1,w109,w3,w4,w5],[w57,w0,w1,w3,w4,w5,w46],[w101,w0,w1,w3,w4,w5,w16],[w183,w32,w0,w1,w3,w4,w5],[w183,w0,w1,w3,w4,w5],[w327,w2,w0,w1,w3,w4,w5],[w64,w17,w0,w1,w3,w4,w5],[w64,w17,w0,w1,w7,w4,w5],[w64,w2,w0,w1,w3,w4,w5],[w64,w2,w0,w1,w7,w4,w5],[w77,w12,w2,w0,w1,w3,w4,w8],[w77,w2,w0,w68,w1,w3,w4,w5],[w77,w2,w0,w1,w3,w4,w5],[w77,w2,w0,w1,w3,w4,w5,w8],[w77,w2,w0,w1,w3,w4,w8],[w77,w2,w0,w1,w7,w4,w5],[w229,w2,w0,w1,w3,w4,w5],[w229,w2,w0,w1,w3,w4,w5,w8],[w37,w188,w2,w0,w1,w4,w5],[w37,w2,w0,w1,w4,w5,w211],[w37,w2,w0,w1,w4,w5,w22],[w150,w2,w0,w1,w3,w4,w5],[w65,w23,w0,w1,w3,w4],[w65,w23,w0,w1,w3,w4,w5],[w65,w12,w0,w1,w3,w4],[w65,w12,w0,w1,w3,w4,w5],[w65,w2,w0,w1,w3,w440,w4],[w65,w2,w0,w1,w3,w4,w22],[w340,w2,w0,w1,w3,w4,w5],[w49,w0,w1,w3,w4,w5,w46],[w116,w0,w44,w1,w3,w4,w5],[w116,w0,w1,w3,w4,w5],[w23,w0,w132,w1,w3,w4,w5],[w23,w0,w1,w3,w124,w4,w5],[w23,w0,w1,w3,w7,w4,w5],[w23,w0,w1,w3,w4,w5],[w23,w0,w1,w3,w4,w5,w8],[w23,w0,w1,w3,w4,w5,w22],[w23,w0,w1,w7,w4,w5],[w152,w2,w0,w13,w1,w3,w4,w5],[w24,w2,w0,w14,w1,w4,w5],[w95,w0,w1,w3,w4,w5],[w188,w2,w0,w1,w3,w4,w5],[w347,w2,w0,w1,w3,w4,w5],[w189,w2,w0,w1,w3,w4,w5,w8],[w189,w2,w0,w1,w7,w4,w5],[w354,w2,w0,w1,w3,w4,w5,w8],[w12,w32,w0,w1,w3,w4,w5,w8],[w12,w32,w0,w1,w7,w4,w5],[w12,w104,w0,w1,w3,w4,w5,w8],[w12,w2,w361,w0,w1,w4,w5],[w12,w2,w0,w14,w1,w4,w5],[w12,w2,w0,w13,w1,w4,w5],[w12,w2,w0,w68,w1,w3,w4,w5],[w12,w2,w0,w1,w20,w4,w5,w8],[w12,w2,w0,w1,w60,w4,w5,w8],[w12,w2,w0,w1,w3,w4,w46,w8],[w12,w2,w0,w1,w19,w4,w5],[w12,w2,w0,w1,w21,w4,w5],[w12,w200,w0,w1,w3,w4,w5],[w12,w0,w408,w1,w3,w4,w5],[w12,w0,w1,w3,w438,w4,w5],[w355,w2,w0,w1,w3,w4,w5,w8],[w154,w2,w0,w1,w3,w4,w5,w8],[w238,w17,w0,w1,w7,w4,w5],[w238,w2,w0,w1,w7,w4,w5],[w17,w32,w0,w1,w7,w4,w5],[w17,w2,w0,w1,w19,w4,w5],[w17,w0,w45,w1,w3,w4,w5],[w17,w0,w45,w1,w7,w4,w5],[w17,w0,w1,w20,w4,w5],[w17,w0,w1,w3,w4,w5,w91],[w17,w0,w1,w3,w4,w5,w8],[w17,w0,w1,w19,w4,w5],[w17,w0,w1,w7,w4,w5,w91],[w17,w0,w1,w7,w4,w5,w8],[w32,w2,w0,w13,w1,w3,w4,w5],[w32,w0,w132,w1,w3,w4,w5],[w32,w0,w45,w1,w3,w4,w5],[w32,w0,w1,w123,w4,w5],[w32,w0,w1,w3,w4,w5,w261],[w32,w0,w1,w3,w4,w5,w46],[w357,w2,w0,w1,w7,w4,w5],[w103,w2,w0,w1,w3,w4,w5,w8],[w103,w2,w0,w1,w7,w4,w5],[w103,w0,w30,w1,w3,w4,w5],[w103,w0,w1,w3,w4,w5,w92],[w47,w0,w1,w3,w4,w5],[w47,w0,w1,w3,w4,w5,w16],[w192,w0,w1,w3,w4,w5,w22],[w104,w2,w0,w1,w3,w4,w5,w93],[w240,w2,w0,w1,w3,w4,w5,w8],[w48,w2,w0,w1,w3,w4,w5,w8],[w48,w54,w0,w1,w3,w4,w5],[w48,w0,w248,w1,w3,w4,w5],[w48,w0,w30,w1,w3,w4,w5],[w48,w0,w1,w20,w4,w5],[w48,w0,w1,w3,w4,w5,w46],[w48,w0,w1,w3,w4,w5,w92],[w48,w0,w1,w3,w4,w5,w8],[w155,w2,w0,w1,w3,w4,w5,w8],[w155,w0,w1,w3,w4,w5,w8],[w2,w87,w0,w1,w4,w5,w262],[w2,w87,w0,w1,w4,w5,w22],[w2,w369,w0,w1,w3,w4,w5],[w2,w372,w0,w1,w3,w4,w5],[w2,w88,w0,w1,w3,w4,w5,w8],[w2,w88,w0,w1,w7,w4,w5],[w2,w54,w13,w1,w3,w4,w5],[w2,w54,w1,w20,w3,w4,w8],[w2,w54,w1,w60,w3,w4,w5,w8],[w2,w54,w1,w3,w21,w4,w5],[w2,w0,w381,w1,w3,w4,w5],[w2,w0,w382,w1,w3,w4,w5],[w2,w0,w44,w1,w20,w4,w5],[w2,w0,w44,w1,w3,w4,w5],[w2,w0,w44,w1,w3,w4,w5,w8],[w2,w0,w44,w1,w7,w4,w5],[w2,w0,w159,w51,w1,w3,w4,w5],[w2,w0,w159,w1,w3,w4,w5],[w2,w0,w51,w1,w20,w4,w5],[w2,w0,w51,w1,w3,w4,w5,w212],[w2,w0,w383,w1,w3,w4,w5],[w2,w0,w80,w1,w3,w5],[w2,w0,w14,w13,w1,w3,w4,w5],[w2,w0,w14,w1,w3,w4,w5],[w2,w0,w14,w1,w3,w4,w5,w16],[w2,w0,w14,w1,w3,w4,w5,w8],[w2,w0,w14,w1,w3,w4,w8],[w2,w0,w14,w1,w7,w4,w5],[w2,w0,w14,w1,w4,w5,w16],[w2,w0,w14,w1,w4,w5,w22],[w2,w0,w13,w1,w3,w4,w5,w8],[w2,w0,w398,w1,w3,w4,w5],[w2,w0,w246,w1,w3,w4,w5],[w2,w0,w68,w1,w3,w4,w5],[w2,w0,w406,w1,w3,w4,w5],[w2,w0,w409,w1,w3,w4,w5],[w2,w0,w247,w1,w3,w4,w5],[w2,w0,w45,w1,w20,w4,w5],[w2,w0,w410,w1,w3,w4,w5],[w2,w0,w90,w1,w3,w4,w22],[w2,w0,w412,w1,w3,w4,w5],[w2,w0,w82,w1,w3,w445,w4,w5],[w2,w0,w82,w1,w3,w4,w5,w22],[w2,w0,w203,w1,w3,w4,w5],[w2,w0,w413,w1,w3,w4,w5],[w2,w0,w248,w1,w3,w4,w5],[w2,w0,w1,w20,w207,w3,w4,w5],[w2,w0,w1,w20,w21,w7,w4,w5],[w2,w0,w1,w20,w21,w4,w5,w22],[w2,w0,w1,w20,w7,w4,w5,w8],[w2,w0,w1,w20,w4,w5,w111],[w2,w0,w1,w20,w4,w5,w16],[w2,w0,w1,w20,w4,w5,w46],[w2,w0,w1,w135,w4,w5,w16],[w2,w0,w1,w135,w4,w5,w22],[w2,w0,w1,w109,w3,w4,w5,w8],[w2,w0,w1,w109,w7,w4,w5],[w2,w0,w1,w109,w4,w5,w22],[w2,w0,w1,w123,w4,w5,w46],[w2,w0,w1,w123,w4,w5,w22],[w2,w0,w1,w60,w3,w4,w5,w8],[w2,w0,w1,w60,w7,w4,w5],[w2,w0,w1,w60,w7,w4,w5,w8],[w2,w0,w1,w60,w4,w5,w22],[w2,w0,w1,w60,w4,w5,w93],[w2,w0,w1,w207,w3,w4,w5],[w2,w0,w1,w207,w3,w4,w5,w8],[w2,w0,w1,w434,w3,w4,w5,w8],[w2,w0,w1,w3,w254,w4,w5],[w2,w0,w1,w3,w125,w260,w4,w5],[w2,w0,w1,w3,w125,w4,w5,w8],[w2,w0,w1,w3,w125,w4,w8],[w2,w0,w1,w3,w257,w4,w5],[w2,w0,w1,w3,w257,w4,w5,w8],[w2,w0,w1,w3,w19,w21,w4,w5],[w2,w0,w1,w3,w19,w4,w5,w8],[w2,w0,w1,w3,w19,w4,w8],[w2,w0,w1,w3,w208,w4,w5],[w2,w0,w1,w3,w21,w4,w5],[w2,w0,w1,w3,w21,w4,w5,w8],[w2,w0,w1,w3,w209,w4,w5],[w2,w0,w1,w3,w260,w4,w5],[w2,w0,w1,w3,w210,w5,w8],[w2,w0,w1,w3,w4,w5,w137],[w2,w0,w1,w3,w4,w5,w16],[w2,w0,w1,w3,w4,w5,w211],[w2,w0,w1,w3,w4,w5,w127],[w2,w0,w1,w3,w4,w5,w46],[w2,w0,w1,w3,w4,w5,w91],[w2,w0,w1,w3,w4,w5,w262],[w2,w0,w1,w3,w4,w5,w212],[w2,w0,w1,w3,w4,w5,w449],[w2,w0,w1,w3,w4,w5,w450],[w2,w0,w1,w3,w4,w111,w8],[w2,w0,w1,w3,w4,w16,w8],[w2,w0,w1,w3,w4,w98,w22],[w2,w0,w1,w3,w4,w98,w451],[w2,w0,w1,w3,w4,w46,w8],[w2,w0,w1,w19,w21,w7,w4,w5],[w2,w0,w1,w19,w7,w4,w5,w8],[w2,w0,w1,w19,w7,w4,w8],[w2,w0,w1,w208,w7,w4,w5],[w2,w0,w1,w21,w7,w4,w5],[w2,w0,w1,w21,w7,w4,w5,w8],[w2,w0,w1,w21,w4,w5,w22],[w2,w0,w1,w7,w4,w5,w16],[w2,w0,w1,w7,w4,w5,w46],[w2,w0,w1,w7,w4,w5,w91],[w2,w0,w97,w3,w4,w5],[w2,w132,w1,w3,w4,w5,w8],[w2,w44,w1,w3,w4,w5,w8],[w2,w51,w1,w3,w4,w5,w8],[w2,w13,w30,w1,w3,w4,w5],[w118,w0,w1,w20,w3,w4,w5],[w118,w0,w1,w3,w4,w5,w22],[w53,w88,w0,w1,w3,w4,w5],[w53,w0,w1,w20,w3,w4,w5],[w53,w0,w1,w3,w124,w4,w5],[w53,w0,w1,w3,w4,w5,w22]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7_1 : LevelN true stop_T 7 stop_d_7_1 := levelStep_fast (nl := 260) (nx := stop_x_6) (decHints stop_P 7693 [0xe07b19940100790,0x7b3b553b6615b2df,0x200b880b044cf400,0xbdb7b8b2df7b7b02,0xdfab1df661c0e7bd,0xb921905fab2dfdf1,0xf7b0e67b9b2df022,0xc2df7b48d17b1005,0xf10010fb7b08d7b0,0xf5544117b37b2c2d,0x9fb6fa6f523df80,0xf1c2dfdbdb220b0b,0xc80f19f4c2df3c2d,0x4a02df7c1df661c1,0xc7bcb2df027b6c24,0xf9b24006047b6466,0x609b90f4c7f67b90,0x6db0c7b60044007b,0x2e00e60c6440e6db,0xaa2df3bdbdb3bd7f,0x1ccbcb1c8c2df33,0xc1df3bdb333b02fe,0x7667502dfdb3bcb2,0xf0766776673cb31c,0xb663bdb0c7e06c2d,0x60c366ac2df6a2fd,0x33b0440100100cb6,0x203830b047400335,0x2df4c1df667b302,0xe03240f377330f7,0x30233b353036023,0xfb0e301100b38320,0x4b33422df1e1df33,0xb11be2df14b550e1,0x101012b12b330b4,0xbab1a1bb114b12b1,0x19ab4b915b14b8b8,0x91771b911419aa0e,0x1b1a190091001a11,0xe141911ea0e1991a,0x1a1936631b91b91,0x8d1e91a1b1919910,0x177b0f990e499a0f,0x2df99ae0df927f19,0x6b94b998f0df99cc,0x8f0dfae0dfae0df9,0x4b14b114b998f0df,0xbab1a1a12b1bb331,0xe14b5b1005b0e18,0x7b94bf0e93399399,0x22dfbe1df7b92b7b,0x5b90090914b11eae,0x41911ea0e191190e,0x19136631b91b91e1,0x1b0e1911991001a1,0x1fb30e12b30e191a,0xe03138b35c3391f,0xf03303ab3761df13,0xaa1e033c22df9e1d,0x2e1a1a13e01b1b11,0x5b1e0a1b1e01b11b,0x1b1b5b12b4b14baa,0xdf5b15ba104fe04b,0xba4bc02dfa1ba9c1,0x4b4b12b15b11b1a5,0x22020030211b5b1b,0x30b210e0323533b0,0x2b1e12b12b044038,0x291001318bab1313,0x10e289891e5096b0,0xe292922523119115,0x1001880e584b6b0,0x87000e2705757044,0x6b23119112152287,0x870e272327558237,0x4903b55904401001,0xdf920020b9890094,0xf96b999f0df99be0,0xdf9f0dfbe0dfbe0d,0x9f20240034b999f0,0x2301002320240033,0x5024032323232320,0x30117758228132e1,0xe0323533b0220100,0xb12b04403830b210,0x132b0e10d2df0e12,0x3013318bab0e131,0x30b113533b023010,0x21df2bfb2b044038,0xb941df311d2df31d,0x941dfd21df0e1332,0xb3101035bb310e3,0x2b10101012b12b11,0x8bab1a3bb1bb1161,0x6b717ab3315b138b,0x1001a19111b7117a,0x17aa1b1376b13009,0xa3a37b37b3161b73,0x1a19111b31b31e1,0xaa1b37b131161910,0xe1313bb31b330e13,0xbab131a3bb131bb0,0x13110e015b0e13a8,0x67b32e17b35b3116,0x6161a636db0c7b63,0x1e161165b6360060,0xdb0c7b0607b67b7b,0x6061618b665c8b6,0x11ab660c60c6906,0x1a15e01b1b11aa1e,0xa1b1e01b11b2e1a,0x1b5b13314baa5b1e,0xf5b133104fe04b1b,0x667302dfa1ba0c1d,0x217667716131317,0x23533b0fb302003,0x2b12b02203830b20,0x3718bab13162b1e1,0x1a3a303de2df01,0xa19111b31b304131,0x4d2df130e13193e1,0xb331e1313aa1b133,0x3cf2dfee2df30931,0x4434003eb38b3003,0xdf917f9112d3ab30,0xf31319d90df39c90,0xfc90dfa335af11b8,0xd2df0e35b38bd90d,0x6b00e100712d0e35,0x11b7870110a75707,0xb130e17191e1a191,0x1b711317aa1b1376,0x633df6b304130031,0x38304403b3530033,0xf33c90df96b9110b,0x6b1120f31319d90d,0x38bd90dfc90dfa33,0x772122062d1e35b,0x57076b0100126b73,0x9115228787022057,0x23275582376b2311,0xbb7d2df1e07bb872,0x6b6b116bb0fa0f6b,0x2dfdb1dfbdbd77,0x10010b0b22cdcd55,0xb353033633df6b30,0x3355220b38304403,0xb1df5336b221190b,0x10b1e30b35ff1dfc,0x4403b559076b0100,0xfa0f920020b9890,0x1df4b1dfbd96b99b,0x29e2df2206b9cd7f,0x1229e2df28225231,0x21e81e506b6b0100,0x1e27b50e85581152,0x181159e2df29e2df,0x7b0885507b0100e,0x71e24221e82e587b,0x7b0100e181158d2,0xe82e587b07b08855,0x7079b02210070e21,0x4b111b7872002a75,0x7bb1311711b1e1a1,0xe01b711317aa1b13,0xe01b71b71e1a7a74,0xa1e1be01bbe1a113,0x1a7a73e01e11ea1b,0xb1e1a1e01b71b71e,0xb71e17aa7a1bae01,0xe00e1bd2df1171b1,0xb31f52df1e1a3a31,0xe00e1a113e01b31,0xba0e1a11be01b2e1,0x5000e131b2e11ea1,0x1a1e01b3413113,0x33e01e1e7f3111b1,0x5f33e1313aa3a1b1,0xb0e170e1331b1b31,0x32b1030103e12b12,0x18baba333b7b0301,0xb1127211331b35b7,0x30100e12b1e12b12,0x333b8bab7b030130,0x7b0111b335b71a,0xd10013b553b04401,0x2120010b880b018,0xb8b17bab1e18b17b,0x18d0e18b0eab17b8,0xaf7af0e1e7f32e19,0x1b1e7b1b1b17baa6,0xc6f0010c6f0e12ea,0xe134e1030e11e1b,0x1e18af1313a35b33,0xe1318bab2e31b35b,0x1b0e18af111ea06f,0xa1ba1e13fbf7f31e,0xb1b325f6e13aa31e,0xea04b0016e010031,0xb3a1b1e01e1b1e11,0xf03004f332b01014,0xf1dfa335b37b333a,0x31b35b1e7832df5,0x13e08d2df37e1011,0xaba335b133103101,0xb35b31313131008b,0x6fe09e11e0733731,0xe17aa71ea1ba1e10,0xbd4e04b71b1b75,0xf7070e0cd0e09af3,0x1a5ba5b351df731d,0x4e1001b5b1b5b313,0x3af0307b31303010,0x70e1a335b8b38bab,0x1e0111b335b3ab71,0xdf2b138af12b12b1,0x3e019e02b12b19d2,0xdf5d8b335d0e09af,0xb3251df8bab8b631,0x2dab3e3ab32d35d8,0xdfad2df6b6b40943,0x2218d3e2df16b4e2,0xf10b1150106b016b,0x16b016b11613df1b,0x1e6b0e16b10b1150,0xb558bab220b0b55,0x221e55e11e25e10b,0xbaaf71e80e27e2df,0xe275571e5851e27b,0x7570440100178875,0x15228787000e2705,0x2272325823238112,0xd03b553b04401001,0xe0120b880b000e18,0x8b8bab1e18b11210,0xb18bab18babab16b,0x2bb0126b6b118d1a,0x1153282823252520,0x696b038585322813,0x12b0011411310016,0x31e150011312b100,0xaba310e00b10d2df,0x5f10010e60e35b8b,0x5914001922942124,0x580098557b991911,0xb28225224b222b12,0x1811530014b10e24,0x82288554b6b4431e,0xb333df6b944880e5,0x3e0df96be13df996,0xf1f0df1f0df3e0df,0x2df6b996b41f023d,0xa0f6b6b003e2dfcc,0x4b446bae2df6bb0f,0xf3e0df220b0b554b,0x4090199060991f0d,0x6606b4b4b1bb2660,0x40210226b4bb1bb2,0x4b0c21df2bbb2b4,0x94b4b92b841df04b,0xdd0300300f4b4bbb,0x21df554bbb22334b,0x40b4b4b00f841dfc,0x250e2bb212dd4b4,0x122a23df282020bb,0xb1810bb00115bb1e,0x9448858554b4b22b,0xb31df2b00334bf3,0x35000e392b751df0,0xfc2f33e00b344343,0xe3d2f751dfb31d,0x551e0911900a11e,0x9191a1b1a3391b2e,0x1a3e031191e0a100,0x1b91911e00ea1b55,0x6b90026b01b1b119,0x11916b90016b091,0xf31eb18b101fe2df,0xb12b31ab1ab11d2d,0xaba31e1312b13112,0x5102bb0110e35b8b,0xb12b310b181313b1,0xbaba30e132b13112,0x12b000e140e135b8,0x18b11e011312b100,0xab11d2df311411eb,0x35b8baba310e0ab1,0x2b002f2bbb2b440e,0xb92b2b92b33f02b0,0xeb02f2beb2bbb2bb,0x2c2b33f0302b2b03,0xaa2bbb1132b2b32b,0x45b5b2b02f33f02f,0x10912e010023f2b4,0x1b91b5e01ea110e0,0x9191a1b1a32b939,0x9eb1101092b3e010,0x2b939ab92d0e098b,0x95b012dfdc1dfaa3,0xbeb7e101107e192b,0xb0e18f2df11eb8b8,0xe1a113bbbaf31ea,0xb8b38b8beb8babeb,0xb34115b2e18b3eb8,0xaf193132e19131ea,0xa1b1a6b2df0902bc,0x4910101091e1914e,0xfcaf00111b990e1b,0x9b3032e091914d2d,0xba5be41df231dfbd,0xf2df19bbaf9bcda5,0x1b5b1b5b49b41411,0xf2beb2b70f2bbb00,0xb33f032b02b3eb02,0x32b5f2df2b32b2c2,0xf3ebbb02feb5d2df,0xcbb13bb8f2df3f2d,0xb6f2df08f333fbb2,0xeba3eba02f31af3b,0x2f333f6deb2c02f,0xf32c5b302f3eb02f,0x33f2c33f30e45b33,0x10e31310e97b333f,0x7b2df0902bbf2df1,0x2b8bf41df331dfaa,0xf2df2b995b8b99eb,0xd2d2b49404090995,0x2df0055f011ab992,0x30e09b091915afbf,0xe41df231dfbd9b30,0x8f9b9bcd8beb8beb,0xf9f2df0e9b6f2df0,0x2dab2d49b4148f2d,0x402016b533df00ab,0x73ae2df104bfc2df,0x11aa060018e01010,0x2b0e100a1b001b1b,0x110e010e011ec2df,0xa1b1a661b1b1e0aa,0x3fe09e13e02b11b1,0x8b8b5c8bab5c1e10,0xabbe036635e13663,0x64b361e1a6638b,0xf6133d2df61617b1,0x1060e1a6a1b8b2d,0x15101fb01e161b60,0xb01400b18130013b,0xab0e132b13112b12,0x223216016006338b,0x8130013b15101fb0,0xb1311512b01400b1,0x2b100338bab22130,0x1b225512b11004af,0xf611e04b1a1b661b,0x6156a1bfb6133d2d,0x1ea04fe161b62212,0x667b1e1b0e1eaf11,0x1a662ea1ba1e1ecf,0x60e11b661b62f6e,0xdf667bfcf61103df,0x1a665b8b68babcb2,0x65b6ab62f63e160e,0x6017b060102e11b6,0x60e1a663b8bab7b0,0xb01fb6111b665b61,0x21660160061b5ba5,0x191617b02600649f,0xe4315b3a36631914,0xb7b0e35b31b31130,0xbf602df3c1df3667,0x1919190e17bf1e36,0xb91b1e11ea0e190e,0x910091a1b366391,0x1b91b1e11ea19110,0xb02fe191a1b36639,0xe1303df11eb8b8be,0xabeb1e136631eab0,0x43e136638b8beb8b,0xb6196160e1913663,0xaa6a1b9b2df667b2,0xb61b463e160e1a66,0x7b19611e0111b661,0x161a66aa6a1b7b66,0x6111b661b61b463e,0xe67b95f9b91617b,0x16166a665bdb0c63,0xe61b665b46414,0x17b64191617b6026,0xc630e67b92f9b916,0x41416166a665bdb0,0xe19115661b665b46,0xb7b9291e29090102,0x8990e84e587b0902,0x24090100e1911522,0x9982e587b0909272,0xf997b0310901228,0x3b07b6033940f333,0x9890b0494009955,0xef1dfbb1df7b9022,0xdf97b9901019194b,0x402b99651df99a31,0xb04940099553b04,0xfa31df7b90220989,0x23230240694b651d,0x2323232023031010,0xb797758220240323,0xe477a0f6c74b734,0x37006b6b377b0f77,0xf2f0df4e0df4e0df,0xf737732f0df74e0d,0x2f2e734b2f0df786,0x66712df4d1dfdb3a,0x607ac2df6631c6b7,0xca2df72277234b11,0x1dfe21dfe21df377,0x773a41dfe0f3a4,0x2b12b0100e12b0e1,0xe566880e22b25522,0x6601e8220e02b21,0x20030101312b258,0xe0323533b66fb32,0x5c1df02203830b27,0xbf2231e177802df,0x2023536622e23df2,0xe18332355844382,0x35660e230e203010,0x4403838220e03235,0x63a5f30f7f32580,0x30108af313202460,0xb223533b332e2330,0x2dffc1df04403830,0xb046f23df3013321,0x171001017a03df6,0x703b751e76b6b317,0x6bf3770b78700744,0xbf76bff12dfcd1df,0x8b110022117bf737,0xabab11233df1bb8b,0xb0e1fb55bb033df,0x15b10e8bab1a660b,0x6a03dffb39babab4,0x4b0202124b0e1017,0xa55a4b4b12b114b1,0x1a70071b881b2002,0xe1211e29e11b1a1b,0xe2c03df221e51e81,0x71e21e58571c1c70,0x3471e275571e2788,0x101a3f26b236b407,0x5776b2340400e120,0x3228787000e27057,0xb1870e2723275582,0xb0730270e2022634,0x16b6b0023b3f2bfb,0xdf6b2bf776b6b001,0xf553cf0e1cfbbba2,0xb210f238f23cf3c,0x131ce2df3101010b,0x51e36b2243043401,0x20b38300344303b3,0xb35612df3d1df532,0xdaf0e10b3d8f2e30,0x8f6c16f2d2df118f,0xe1df01e2e5f32af2,0xe21e0b1e5232dff,0x2bf4431203df30e1,0xdf0f1df01e2e5f37,0xe230b0b75375332,0xe1fc4206b076b9b,0x330e230e21203010,0x3838220e0323535,0x6b01101013258044,0x70220575776b2370,0x7223275582322878,0x36b6bbd770101998,0x3b77cd6b6b3633df,0x20b880b04403b55,0x102dfeb1dfbdbd20,0x1094b010196bcdcd,0xb04409553b6b910,0x1df131df92002989,0x1019d41dfd41df13,0x3b7577bbbb320200,0xf3770b787270e072,0x700f8f1df5b1df6b,0x20100e1dd77337bf,0xbb21e5770e2bb0e,0x2582570071e8220e,0x2b1002b1e12b0e18,0x668802020552bb22,0x90e18892820e5825,0x55a19119190100e1,0x1a70079891b0110a,0x7b37b30300391a1b,0xf3d02dfac1df3322,0x1010020237bf776b,0xb38320023b35313,0x330e138b8bab0440,0x2df0101240e101ab,0x11020211fb04032c,0xb881b2002a55a1fb,0x197bd6f1a1b06601,0x7b9101092b901019,0x209890b04409553b,0x194be02dfbc1df02,0x90e19190100e190e,0x9891b0110a55a0e1,0x212246091a1b0660,0xe6f3c2df21229f02,0x112466b33bafb6f4,0x8bab36361823df22,0xe163630414413636,0x58444b2df623bf63,0x4b1226861f626256,0xb62a23df61e160e1,0x262566558ab2df64,0x102e1226886f0f6,0x6587b0607b627b06,0x668686260e256655,0x6024060100e1228,0x686242566556587b,0x6b0024b1bb228668,0x312b1e101022b126,0xb258552551e20bb0,0x4b16688400282822,0x2df62b23df61e161,0x6f0f6242566558eb,0x100e160e19122688,0x6587b0602b629060,0x668686260e256655,0x9060100e16191228,0x42566556587b0602,0x1022642286686862,0x2551e209b09b1e10,0x8400282829b25855,0x1e1266431f2df668,0x62425658c7f629b6,0xf39b61161226861f,0x9f4456566db0c6c7,0x1011e60b60bfd65,0x3b77bb9b20209bbb,0x2dfad1dfdb9b53b5,0xb880b260e09b2d1,0x662007669b1c2002,0xdf1e1264002bb1bb,0x202012b020211be2,0xb028bab53b54b12b,0xb884b14b2b101204,0xe7019b00e740040,0x70bb9b11009b9b6b,0x2df2e1dfbd9b0e70,0x5b6b6c449bcdaa52,0xb0bb9b02029b9b5b,0x1df53b53bbd9b709,0xb9bcd0202e12dfbd,0xf109b7010010b880,0xf49b0dc429b727a7,0x6bdc4c3f9b0770b7,0x9bbb9b9b009b0ebb,0xcf0cf9b0e7070c5f,0xfc3f9b00f00f2cf0,0xd6b6c460f9b49b2c,0x104b0101e14b1ddd,0x3b54b12b202012b3,0x2b101204b028bab5,0x21140040b884b14b,0x525772e29b201011,0x9b8202209b02581e,0x29b0711f40041e82,0xbb0100e12bb1409b,0x81e5252e2bb2bb10,0xb23df820220bb025,0xbb9b010140041e82,0x1df53b53bbd9b1e7,0xb9bcd0202622df3e,0xb1b1df610010b880,0xe6721dff9f9b9665,0xb66db660bdb0c630,0x60c660b464640b60,0xb60100e160e17b16,0x6556587b0607b627,0x868620202060e256,0x27b060102e122866,0x25665565840407b6,0x866868620202060e,0x4027b060100e122,0x202060e25665584,0xfb02021122866862,0x66aa6a1b3060fb61,0xb060201235f60e15,0x160e190e18661b61,0x7b0602b62960100e,0x202060e256655658,0xe19122866868620,0x602b61960100e16,0x60e1566aa6a1b7b,0xe18661b61b610101,0x840402b629060104,0x202060e25665565,0x9b0200e286686862,0x2665663bdb0c63fb,0x191668660b060206,0x87b0602960100e16,0x620202060e256655,0x101616697b228668,0xb63bdb0c67b7b960,0xb640406066565663,0xb110066868660b60,0x6a6db0c636060fb9,0x60100165b46440e,0x67b60607b7b11060,0x260b62626656db0c,0x6017b06010110200,0x6212a663b8bab7b0,0x121010201b665b61,0xb7b06017b060100e,0xe1a6a663b63b8ba,0x11b61b665b65b616,0xb7b616160067b7b1,0x6656db0c62b60607,0xf2df0200260b6262,0x49bdc52f03a7f233,0x2f9b6b33b7f3008f,0xdf9bbb00bbbbdc44,0xf9bbb30309b9b6f2,0xf2cf0cf0cf9b33c5,0xcf6b6c9b42f0cf0c,0x2cf2cf460f9b49b2,0xf2b102b010312bbb,0x3b1120bb0332b1f5,0x2df5e1df8b2b53b5,0x2d40040b880b1182,0x2df9b10100e10e2b,0x53b53b332e29b18f,0xb22112dfec1df0e,0x2f9b0b0b40040b88,0xf409b311f39f2df5,0x1303df9b0e129be8,0xb1c2df9b9b77229b,0x902df6c1df4c2df9,0x9f9b6cf9b9b4455,0xf0e17b6c11220b0b,0x32207b010eaf103d,0x1df46c4043037b7b,0xc53b53b55312df0d,0x407b06c6c623df6,0x97b2280b80e0b6c4,0xb22301049131310e,0x1df8b1df7b0902b7,0x90994b95953b55bf,0x7b228990e0b94040,0x11301049131310e9,0xdf331df7b0902b7b,0x92b95953b2b8bf41,0x990b2d2b94040909,0x21e55e1211e27e18,0xbdb71e80e2c23df2,0xe275571e5851e27d,0x8e062e0604b78875,0x20601e363300db0c,0xe626266db0c0200,0x9b1773f7f23df5e0,0x22dfdd1dfbd9b711,0xdf9b033df9bcdaa0,0xf1005b5b49b44133,0x1411494b2e914e2d,0x99b0f4949a0f96b9,0xdf031df979433df7,0xb99c41dfc41df031,0xb0bb04b4b04b04b4,0xb3bdb4b4bbbbb2b4,0xf922df6e1dfdb2b4,0x1c4bcb4b664b861d,0xb1df4b96692b1c99,0xb67b906060119693,0x63b2b6db0c7b0602,0x660c62b690e69db6,0xfb3032b0302b66cb,0x51df773241df35c0,0xdf33fb3033037c3f,0xb04b00e7f51df241,0xde0df7bb370bb034,0xdfde0dfde0df375c,0xf77c73773a0dfbf0,0x1e733bf0df77bf0d,0x307b3030939bf0df,0x41df041df335c7b0,0xc3d51df1e7d51df0,0x304bf3939033037,0xff31df7b0307b303,0x373f31df335cc51d,0x337c33c51df0e7]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_d_7 : List (List Nat) := (stop_d_7_0 ++ stop_d_7_1)
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := (LevelN_append stop_l_7_0 stop_l_7_1)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_7 : 512 = stop_d_7.length := by decide +kernel
def stop_d_8:=[[w138,w2,w0,w1,w3,w4,w5],[w138,w2,w0,w1,w3,w4,w5,w8],[w42,w6,w2,w0,w1,w4,w5],[w42,w2,w0,w1,w3,w4,w5],[w42,w2,w0,w1,w3,w4,w5,w8],[w99,w2,w0,w1,w3,w4,w5],[w41,w15,w2,w0,w1,w3,w4,w5],[w41,w6,w2,w0,w1,w4,w5],[w41,w10,w2,w0,w1,w3,w4,w5],[w41,w26,w0,w1,w3,w4,w5],[w41,w57,w0,w1,w3,w4,w5],[w41,w49,w0,w1,w3,w4,w5],[w41,w32,w0,w1,w3,w4,w5],[w41,w2,w0,w132,w1,w3,w4,w5],[w41,w2,w0,w1,w3,w7,w4,w5],[w41,w2,w0,w1,w3,w4,w5,w8],[w41,w2,w0,w1,w3,w4,w5,w22],[w41,w2,w0,w1,w7,w4,w5],[w76,w25,w2,w0,w1,w3,w4,w5],[w76,w15,w2,w0,w1,w3,w4,w5],[w76,w10,w2,w1,w3,w4,w5],[w76,w2,w0,w1,w20,w3,w4,w5],[w76,w2,w0,w1,w3,w4,w5,w22],[w140,w2,w0,w1,w3,w4,w5],[w25,w15,w2,w0,w1,w4,w5],[w25,w6,w2,w0,w1,w4,w5],[w25,w10,w2,w0,w1,w3,w4,w5],[w25,w26,w2,w0,w1,w3,w4,w5],[w25,w57,w2,w0,w1,w3,w4,w5],[w25,w2,w54,w0,w1,w3,w4,w5],[w25,w2,w380,w0,w1,w3,w4,w5],[w25,w2,w0,w44,w1,w3,w4,w5],[w25,w2,w0,w30,w1,w3,w4,w5],[w25,w2,w0,w1,w20,w4,w5],[w25,w2,w0,w1,w3,w4,w5,w92],[w25,w2,w0,w1,w3,w4,w5,w8],[w25,w2,w0,w1,w7,w4,w5],[w264,w2,w0,w1,w3,w4,w5],[w55,w2,w0,w1,w3,w4,w5],[w55,w2,w0,w1,w7,w4,w5],[w73,w10,w2,w0,w1,w3,w4,w5],[w28,w6,w2,w0,w1,w4,w5],[w28,w10,w2,w0,w1,w3,w4,w5],[w28,w2,w0,w1,w20,w4,w5],[w28,w2,w0,w1,w3,w4,w5,w8],[w128,w2,w0,w1,w3,w4,w5],[w141,w2,w0,w1,w20,w3,w4,w5],[w15,w40,w2,w0,w1,w3,w4,w5],[w15,w6,w2,w0,w1,w4,w5],[w15,w10,w2,w0,w1,w3,w4,w5],[w15,w26,w2,w0,w1,w3,w4,w5],[w15,w57,w2,w0,w1,w3,w4,w5],[w15,w49,w2,w0,w1,w3,w4,w5],[w15,w12,w2,w0,w1,w4,w5],[w15,w32,w2,w0,w1,w3,w4,w5],[w15,w2,w54,w0,w1,w3,w4,w5],[w15,w2,w0,w30,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w4,w5,w92],[w15,w2,w0,w1,w3,w4,w5,w8],[w272,w2,w0,w1,w4,w5],[w85,w2,w0,w1,w3,w4,w5,w8],[w74,w6,w2,w0,w1,w4,w5],[w74,w2,w0,w1,w3,w4,w5],[w222,w10,w2,w0,w1,w3,w4,w5],[w222,w2,w0,w1,w3,w4,w5],[w40,w32,w0,w1,w3,w4,w5],[w40,w2,w0,w1,w3,w4,w5,w22],[w62,w6,w2,w0,w1,w4,w5],[w62,w10,w2,w0,w1,w3,w4,w5],[w62,w2,w0,w1,w3,w4,w5],[w6,w10,w2,w0,w1,w3,w4,w5],[w6,w10,w2,w0,w1,w4,w5],[w6,w24,w2,w0,w1,w4,w5],[w6,w12,w2,w0,w1,w4,w5],[w6,w32,w2,w0,w1,w4,w5],[w6,w2,w0,w14,w1,w3,w4,w5],[w6,w2,w0,w14,w1,w4,w5],[w6,w2,w0,w1,w20,w4,w5],[w6,w2,w0,w1,w3,w4,w5,w16],[w6,w2,w0,w1,w3,w4,w5,w8],[w6,w2,w0,w1,w7,w4,w5],[w6,w2,w0,w1,w4,w5,w16],[w6,w2,w0,w1,w4,w5,w8],[w6,w2,w0,w1,w4,w5,w22],[w6,w2,w1,w7,w4,w5],[w129,w2,w0,w1,w3,w4,w5],[w129,w2,w0,w1,w4,w5],[w10,w23,w2,w0,w1,w3,w4,w5],[w10,w23,w0,w1,w3,w4,w5],[w10,w12,w2,w0,w1,w3,w4,w5],[w10,w32,w2,w0,w1,w3,w4,w5],[w10,w2,w88,w0,w1,w3,w4,w5],[w10,w2,w0,w1,w20,w3,w4,w5],[w10,w2,w0,w1,w3,w124,w4,w5],[w10,w2,w0,w1,w3,w7,w4,w5],[w10,w2,w0,w1,w3,w4,w5,w8],[w10,w2,w0,w1,w3,w4,w5,w22],[w10,w2,w0,w1,w7,w4,w5],[w10,w2,w1,w3,w4,w5,w8],[w10,w53,w0,w1,w3,w4,w5],[w27,w2,w0,w1,w3,w4,w5],[w312,w2,w0,w1,w3,w4,w5],[w26,w12,w0,w1,w3,w4,w5],[w26,w2,w0,w1,w20,w3,w4,w5],[w26,w2,w0,w1,w3,w4,w5,w22],[w18,w32,w0,w1,w3,w4,w5],[w130,w2,w0,w1,w3,w4,w5],[w182,w0,w1,w3,w4,w5],[w182,w0,w1,w7,w4,w5],[w57,w12,w0,w1,w3,w4,w5],[w57,w2,w0,w1,w20,w3,w4,w5],[w57,w2,w0,w1,w3,w4,w5,w22],[w325,w0,w1,w3,w4,w5],[w77,w12,w2,w0,w1,w3,w4,w5],[w77,w2,w0,w1,w3,w4,w5],[w37,w2,w0,w1,w3,w4,w5],[w37,w2,w0,w1,w4,w5],[w65,w2,w0,w1,w3,w4],[w65,w2,w0,w1,w3,w4,w5],[w49,w12,w0,w1,w3,w4,w5],[w49,w2,w0,w1,w3,w4,w5,w22],[w23,w2,w0,w1,w3,w4,w5],[w23,w0,w1,w3,w4,w5],[w24,w2,w0,w1,w3,w4,w5],[w189,w2,w0,w1,w3,w4,w5],[w12,w32,w0,w1,w3,w4,w5],[w12,w2,w0,w45,w1,w3,w4,w5],[w12,w2,w0,w1,w20,w4,w5],[w12,w2,w0,w1,w3,w4,w5,w46],[w12,w2,w0,w1,w3,w4,w5,w8],[w12,w2,w0,w1,w7,w4,w5],[w154,w2,w0,w1,w3,w4,w5],[w236,w2,w0,w1,w3,w4,w5],[w17,w2,w0,w1,w3,w4,w5],[w17,w2,w0,w1,w7,w4,w5],[w17,w0,w1,w3,w4,w5],[w17,w0,w1,w7,w4,w5],[w32,w2,w0,w82,w1,w3,w4,w5],[w32,w2,w0,w1,w3,w7,w4,w5],[w32,w2,w0,w1,w3,w4,w5,w8],[w32,w2,w0,w1,w3,w4,w5,w22],[w32,w2,w0,w1,w7,w4,w5],[w32,w0,w30,w1,w3,w4,w5],[w32,w0,w1,w3,w4,w5,w92],[w103,w2,w0,w1,w3,w4,w5],[w192,w0,w1,w3,w4,w5],[w104,w2,w0,w1,w3,w4,w5],[w104,w2,w0,w1,w3,w4,w5,w8],[w48,w2,w0,w1,w3,w4,w5],[w48,w0,w1,w3,w4,w5],[w2,w360,w0,w1,w3,w4,w5],[w2,w87,w0,w1,w3,w4,w5],[w2,w87,w0,w1,w4,w5],[w2,w200,w0,w1,w3,w4,w5],[w2,w88,w0,w1,w3,w4,w5],[w2,w54,w0,w1,w20,w3,w4,w5],[w2,w54,w0,w1,w3,w4,w5,w22],[w2,w54,w1,w3,w4,w5,w8],[w2,w0,w132,w1,w3,w4,w5],[w2,w0,w44,w1,w3,w4,w5],[w2,w0,w51,w1,w3,w4,w5],[w2,w0,w14,w1,w3,w4,w5],[w2,w0,w13,w1,w3,w4,w5],[w2,w0,w79,w1,w3,w4,w5],[w2,w0,w45,w1,w3,w4,w5],[w2,w0,w90,w1,w3,w4,w5],[w2,w0,w82,w1,w3,w4,w5],[w2,w0,w30,w1,w20,w3,w4,w5],[w2,w0,w30,w1,w3,w4,w5,w22],[w2,w0,w1,w20,w3,w21,w4,w5],[w2,w0,w1,w20,w3,w4,w5,w92],[w2,w0,w1,w20,w3,w4,w5,w8],[w2,w0,w1,w20,w7,w4,w5],[w2,w0,w1,w20,w4,w5,w22],[w2,w0,w1,w135,w3,w4,w5],[w2,w0,w1,w135,w4,w5],[w2,w0,w1,w109,w3,w4,w5],[w2,w0,w1,w123,w3,w4,w5],[w2,w0,w1,w123,w4,w5],[w2,w0,w1,w60,w3,w4,w5],[w2,w0,w1,w60,w3,w4,w5,w8],[w2,w0,w1,w3,w436,w4,w5],[w2,w0,w1,w3,w125,w4,w5],[w2,w0,w1,w3,w441,w4,w5],[w2,w0,w1,w3,w19,w4,w5],[w2,w0,w1,w3,w21,w4,w5],[w2,w0,w1,w3,w7,w4,w5,w8],[w2,w0,w1,w3,w4,w5,w111],[w2,w0,w1,w3,w4,w5,w446],[w2,w0,w1,w3,w4,w5,w16],[w2,w0,w1,w3,w4,w5,w447],[w2,w0,w1,w3,w4,w5,w261],[w2,w0,w1,w3,w4,w5,w98],[w2,w0,w1,w3,w4,w5,w46],[w2,w0,w1,w3,w4,w5,w92,w22],[w2,w0,w1,w3,w4,w5,w448],[w2,w0,w1,w3,w4,w5,w8,w22],[w2,w0,w1,w3,w4,w5,w8,w93],[w2,w0,w1,w3,w4,w98],[w2,w0,w1,w435,w4,w5],[w2,w0,w1,w255,w4,w5],[w2,w0,w1,w110,w4,w5],[w2,w0,w1,w19,w7,w4,w5],[w2,w0,w1,w443,w4,w5],[w2,w0,w1,w7,w4,w5,w8],[w118,w0,w1,w3,w4,w5],[w53,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 512) (nx := stop_x_7) (decHints stop_P 14078 [0x21a0e150e1010010,0xfe01b0e180e122e1,0xea1ba1e106fe0104,0x6061b661b5e1a662,0x69b63b6db6034df0,0x65e00c6cb6604df,0x5bdb0c6066e0162e,0x1b665b12f161a66,0xce2df22120203e20,0xe250e250e2d03df,0xf3e2303df2280e28,0xe5de122f41fbe220,0x58510ffbfcfb1e81,0xf22120200e21e85e,0x83e250e250e20d3d,0xe25e1714df2280e2,0x80e220f221e55e11,0x2e5851e2dc66fb1e,0x68668e0f6e2566,0x134df1d3df68b3df,0x6cb6ff3df63b6db6,0x1fb6466124df660c,0xdc0e6fbfc63ffb16,0x6262665660bdb0c6,0x122668660be4f69b,0x50e200e2dc3df202,0xdf2280e283e250e2,0x11e21e183f2e1a14,0xe232f221e593f6e,0xe5851e22b662b1e8,0xb1866873f6e25662,0x514b14b0e18b2df4,0x181240e173f214b1,0xb04bf8f01001914b,0x15b1b1b4b165baa4,0x4b12bb3f72e14b0e,0x2b18b4b8bab12b6b,0x1022e1214bab1161,0x80e13b0e150e16e0,0xbe101015e00b0e1,0xab5e8bab8bee01ce,0x1df4b3b2e070e01e,0xbf11df4b332b4b21,0x4b06104b5e04bcb4,0x1b1b4b14b2b15baa,0x1df0e064e071e05b,0x53df0c8f0f11df21,0xb0df10b0dfa13e00,0xf1b43df0e183f1a0,0xe0fc0df1b11bfc0d,0x15ba100fe096f07f,0xfc0dfa1ba0b0df5b,0x12b15b11b1a5ba4b,0xf0d8f01b5b1b4b4b,0xf11b0dfa13e0163d,0x53df0e193f1a1b0d,0xd0df1b11b0d0df1d,0x133102fe0105fe00,0xd0dfa1ba1b0df5b,0x1f4f613131a76a67,0x10075b665b7b3f7,0x1a112e013e0083df,0x42f52f09fe01bbe,0x1ba1e11e01bbe0a0,0xdf12e01e1b5e15ea,0xe01bbe1a11011aa3,0x10a0a1e09e100112,0x70601b01b011051f,0x5e176671ea1ba1e1,0x10e0aa3df017667,0x1b11b2e1a1a11e01,0x1e012e0110e012e0,0x1e1b1e11ea06001,0x213b1512e01a1b1e,0xbf3df2141141132f,0x1014df2b1e1441e1,0x4e012e0116e00b18,0xa5ba5b12b2b11011,0x12b12b12b1008bab,0x4b664b5b1b1b5b2b,0xdb61e0034df06006,0x6cb6af3df69b63b6,0x67e0162e06ee00c,0xb2b161a665bdb0c6,0x12b12b0e1001b665,0xcf3df21141120b15,0xe1040221610b181,0xe1f4f60e12b1060,0x3f06062b12b06010,0xe1a665b62b8babc,0xf0111b665b2b6616,0x1fa0df2b3b16e051,0x42ba3f13b2bfa0df,0xbec0df1824df2b41,0xbe0ec0df2bcb1cb2,0x5e018e051f6e0e8f,0xbfa0df5d8b2b2b5d,0x5d8b2bec0df8bab8,0x2dab3e2bab2b2d2b,0x612260404460202b,0xb656361166e6f2b,0xe60b6862260e462,0x600666cffb60fb00,0x660c6cb6bb63b6db,0xdb6db0c6fb66fbfb,0xf6c6b60c4cf66c66,0xf16b9ecf96b1ab2d,0xe46b20b550b77a5,0x6b0b880bba2df26b,0x3b06b6b06b006b9b,0x1ccbcb1c663bdbdb,0xdb76b6b73e6bbb6c,0xb0df3d0df4b0dfdb,0x66c66c1c1c4b0df4,0xf003d0df3d0df4cf,0xbf04fe0343df913d,0x7373b7db75cf2e0c,0x333b03fe01c7cb73,0xfdb3bcb481df3bdb,0x673cb31c76679a1d,0x434df4bbb1766776,0xbb0b550b7711bb4b,0xe4bb2404df1f3df,0xb64fbb0b880b22bb,0xebb0bb0bbbb0bb0b,0xedb3bdb3b7bbbb70,0xb80df8a1df381df0,0xc1ccbcb1c66b80df,0xdf6c666c1c1c6b6,0x6534df961d80dfd8,0x620b656366b3df16,0x60b6869f3df260e4,0x14df660404460206,0xb06060b6f67b67b7,0x67b0606067b667b7,0xdb663bdb6db0ca6f,0xb660c60c66b0e66c,0xb3b66e019f6e066c,0xb4644b263b4b5654,0xe00b4b8684b0b624,0xb2b5c08fe019f04f,0xdb5cdb8a0df5cdb2,0x4b68a0df64b7c0df,0x64b2b0c2b1c8a0df,0x7c0df4b7cf4b629f,0x5f4c6f44b7c0df66,0xb7f320af12173f2e,0xdf26b0df323e0f2,0xd0df3235d0df236b,0x8e449f4414410e45,0x814b1514b14b10e2,0x50bd3f7115f614b1,0xf6605f70b880b0b5,0xdf5856b0df0b74c,0x87686770b660b75d,0x2120203e202001e2,0x1e2d03dfce2df220,0xe280e250e250e20,0x9f45fce243e24228,0xb62ffb1e81e5de13,0xdf331e85e58525ff,0x33b0dc303002b543,0xcb3121df773411df,0x661133f6f2b310e3,0x383244742270b353,0x6fb6325f332b330b,0x37330f121df411df,0x53df2b100240f373,0x1083f110012121,0x1b0e13b1a1012b01,0xb550b0e12b915b1,0x30b880b2211412b2,0xb2b1e12b112b1366,0xe12b8b8bab12b12,0xf11263df31ab2b4b,0x1313101301001093,0x3fb3fb316313130e,0xb110b38321120b35,0xb1311612b1e12b12,0xd3f70e138b8bab3f,0xec3df0e3002bab3,0xf773311df33b0fb3,0x6312b10e3cb3021d,0x832230e4320b3536,0x3635f6fbfb0e30b3,0x37300f021df311df,0xdf321002dd305f73,0xe23231e230020d3,0x325353221e132323,0x232344383831e242,0x128330e23558660e,0xf22323203233e212,0x6f33e1323232fc3d,0x323535660e230e2d,0x558344338381e242,0xdf110e0118330e23,0x2001212012b02b3,0xe13b1a1be3df2b10,0x2b12b0e1915b11b0,0x120b550b12b112b1,0x8bab36630b880b21,0x2e2ab2b4b0e12b8b,0x3e252e2fc3df221,0x5e11e25e142282e2,0x6671e80e2fd221e5,0x25765671e5851e27,0x110e01178668743e,0x15b1a1012b03b3df,0x2001212615b11b0e,0x2b6160e12b146100,0xb68babfb66fb2b61,0x21215f60e15660b2,0x6118660b62b46121,0xdf1d3df600b3df00,0x4f63b6db60066134,0x2464002660c6cb66,0xf0f2b161fb600426,0xb0c636635f6fb62f,0x6269b665660bdb6d,0x668660b60c464242,0x21b3df1020132f2,0x33b20320f22d3df3,0xf43b35b0df25b0df,0x3cb2cb34d0df2459,0x512b12b10e44d0df,0xb10b1814414410b1,0x880b0e20b550b312,0xdf0b1e43fbf0f30b,0x30b534d0df5855b0,0xe030b831e461f2e4,0x22e1213b0e150e1d,0xe119fe00b0e180e1,0xb638b8beb8babeb1,0x3ab66ab37e18b368,0xd3df30613060316,0x243b356533b60326,0x830b6255f4040044,0x2bfb2bfb0e40b386,0xc2b1c1e4ebdb2beb,0x4ebdbdbeb36632b0,0xf631c0c0c1c07f2e,0xb21feb1e417f3627,0xf3621f6331fdbebd,0x631f34e455f2e421,0x302b03a3f2b331f6,0x4f2d3df30fbfa3df,0xe21f33beb0320fd,0xb331f31f401f43b3,0x2bfb0e431f3cb2cc,0x3e4eb21f2beb2bfb,0xb32b2b32b2c2b31f,0xcfb407f4ebfb21fe,0x3fb69f80f331f2c2,0xdeb2c21feb1e470f,0x1f3eb21f21f331f6,0x2c31f33e401f2e42,0x70e077277331f31f,0x3df823df7323df4b,0xcb7373b7290df733,0x977b23df77890df7,0xdf79b799f4b77a9f,0x7e3f374477eb7290,0x74b34b77890df72c,0xf290df376b778cf3,0x73890df890df290d,0xb0e150e16e021e07,0x3df0e10b0e180e13,0x2014e0df2df0e110,0x21125b12112112a1,0x585ab0b0afe037f1,0x7180b80b50b50b8b,0x2bf73131643df331,0x3003b3111df32e03,0xe23df337e11df3cb,0x31032e0a23df733,0x383244341230b353,0xfc2f30035e03000b,0x20e3d2fe11df111d,0x8e152e15d3df110e,0x10128e15f3df110b,0x65f120b550b5e102,0x3bbb9f30b880b121,0x38b585ab0b121a12,0x4115b12112530b55,0x9b009b30b0b80b3,0x3b9bdb3b1e0234df,0xf69b9b1ccbcb9b00,0x4df904df9b6024d,0x161d14df69b19b1a,0xe09bb04dfc04df9b,0x1df971dfbd9b303b,0xbb9f9bcd50b50be9,0xb80b49b424147f29,0x17d3df1010e20080,0x10122a0e150e100e,0xe11b0e180e1220,0x22a2e157f2e14101,0x55a71f5e18112211,0xb1b881b12175f12a,0xba121a124bbb81f4,0x1b121125a5aa5a51,0x5221e181b81b1212,0x242bb2114df2bb1e,0x2114bb64f41e81e,0xe2bb1e2bb0201201,0xe20e58252552770,0x8822f3f2826b2828,0x1001e1004006b0e1,0x1b2f3baa3b06b6b0,0xb15192e15b1b1b5b,0xb181240e167f210,0xb6b0e16b0e1716b1,0xbab18babab16b8b8,0xe2df4411b2f1ab18,0x4f5f404110404111,0x80e43b0e450e400e,0xcf12167f1e20b0e4,0xc0df21c0df520e4c,0xed0df828ed0df251,0xb182fe0f2dcf91f2,0xb10b1810b1516b16,0xb880e0b1e50b6b16,0xf0b90f6b85f6b0b0,0xb50bed0df5851c0d,0x400747480b80b50,0x823df704b0072720,0x72c0df70077333df,0x177fd0df7cb7373b,0x579b7e9f177fcf97,0x787a7f270e4720b7,0x7790f374b34b770b,0xdf2c0df2c0df376b,0x73fd0df2c0df7fd0,0xdf990047fd0df737,0x190e091009494453,0x99a43df6b90843df,0x15b91b0e93baa900,0x90e4920b55911991,0x91794b70b989b5f2,0x9977f99fb0df96b1,0xdf96b94b99dd0df,0xd0dfdd0dffb0dffb,0x63df770044b1919d,0xdf170e0710020e19,0x7375b7a7076b0b53,0x76b76b797115b71b,0x87f9f270e4720b75,0x390c0df96b9110b7,0xf71719a90df3314f,0xdf0c0df376b6b3b3,0xa90df78ba90dfa90,0x1a90df7d3f71713,0x1001414883df18d0,0x3b06b6b00e10e06b,0x15b1b1b5b18d3baa,0xf21141120b15192e,0xdfda2df110b181d9,0x8b116b195f711ea2,0x8b16bab0e192f0e1,0x8bab18babab16b8b,0x1f83df44118d1ab1,0xe4193df441044044,0xf924410e20b5e452,0xf2eb0df52967f211,0xdf929cd0df25eb0d,0x2f1973f21af92cd0,0xb195155177f9199,0xb14f91987f10b919,0x97f4b0b880b0b550,0xdf585eb0df0b4b6b,0x180b84b50b54bcd0,0xe0712120040070e,0x5b7a7079a3df00e1,0xaa2df2e15b71b717,0xf21141120b1516b1,0xe14b14b710b181c9,0x71311714b0e187f0,0x171318b78bab136b,0xdf770044b0077ab1,0x3df6b70e02474ad3,0x73b7390df700779c,0x719177990df7cb73,0x720b7576b74b734b,0x3770b78704f270e4,0xdf390df30e76b6b,0xdf7390df990df39,0x990df705f7377399,0x99334df6b901001,0xe3df990040094940,0xe15b91b0e93baa95,0xb6b91194b2e916b0,0xb24494c5f299550,0x77cf4b99d5f79989,0x621df811df811df9,0x10014b1919621df,0xb91b9665baa9096b,0x90e71710e96b2e15,0xfdb96b996b4b6b6b,0x50b4b8ba11dfa11d,0xdf9215f616191c59,0xba11df4b49424ca2,0xc93df009b118990,0x3b9bdb3b09b1e3df,0xb64f9b1ccbcb9b66,0x9b97f404df504df9,0x76b85f9b91916b6b,0xdfa71dfdb9b0e76b,0x50b901df901dff91,0x64269b69b9b1c50b,0x1dfb01df4e0f624,0xe47e06b6b80b80bb,0xb7c9a0dfeb0afe09,0xb9a0dfeb8c0df6de,0xdf7c8c0df9a0dfe,0xdf0b93df009b7c8c,0x663b9bdb3b09b1e3,0xb64f009b1ccbcb9b,0x6b9b6b2df2ff3df9,0xdf9b912f97b2df6b,0xfdb9b0e36b36b5b2,0xca0dfebbc0dfca0d,0x49b669b1cca0dfeb,0xf2cbc0dfe4f69b46,0x21e06b6b2cbc0d,0x250e250e2f03df02,0x2203df0e280e280e,0x2202023e09f2df0e,0xce02c2df2e285e25,0x201e85e585de01,0xe20e050e250e202,0xe2614df0e280e28,0x53e0103fe03e3df,0xe5850e25221e08be,0xe01e867f2e282e25,0x7433df07c13df070,0x7cb737373b7611df,0x7a7071074e0421df,0x74e05b71b717315b,0xf010421df611df00,0x1a0e150e1010083d,0xe01b0e180e122e12,0x7aa71ea1ba1e119f,0x6e013e071b1b75e1,0x12e016e012e01001,0x1bbe0a2e09e11e0,0x1b5e15ea1ba1e11e,0x121120b15190e11e,0xe10400e131610b18,0xe17b17b0e107b00,0xbab17b8b8b07b010,0x3ba3b8bab7b07b0a,0xb1b5bb2f1b2f0e1a,0xf12202004e2111b5,0xe2113dfdaf227e2d,0x1e29c51e2c03df51,0xdf22de2df81e21d8,0x252224f2212e21f2,0xde11e2cc2df2285e,0xfbb6c2dfbb1e81e5,0x774771e85e585d7,0xc23df7023df4b70e,0x33dfcb0df77633df,0x74dcb7737bc3b772,0x3df77623dfad0df7,0x71177ec2df4b7172,0x7ac2df370b757a2f,0x74b34b770b787227,0xfcb0df37bb77d7f3,0x73ad0dfad0dfcb0d,0x683df12202001e27,0xf24df51e2114df22,0x81e24c84e23c51e2,0x25e1ad3df228d3df,0x224f221e55e1211e,0x25227bba2f71e80e,0x282e275571e5850e,0xf427278870e24af2,0xb031e04742dc2438,0xcbc0f003b50f50f3,0xd23df7d2df7c0fcb,0x3df73d2dfdcf23df,0xe7f100d2df2e072,0x8d2df22d7f3b553b,0xb222d2df448cf44,0xaf30e030f5e00b88,0xf3b00e7f040f0e06,0xc0fc0f50f50f3b50,0xfad2df5afc0fcbcb,0x7ffc2df2d7f90f25,0x6af2e048cf210ff,0xbcbc0f3b50f50f3b,0xd2df9d2dfd7fc0fc,0xe04d2df5d2df10fb,0xb07af0aaf01d2df6,0xf3b3b550f550f3b3,0xbc0f8cb8cb0bc0,0xe0c0f5e050f05fe,0xf3bcb50f3b0e07af,0xf50f3b50f3bc0f50,0x3e021e0cbc0fcbc0,0x25b12112112a1201,0xe16e020583df1211,0xb0e180e13b0e150,0x5e2df0e1703df0e1,0xbae015e010017e0,0x80b50b50b8b585ab,0x2522020200fe080b,0x1e020093df2e285e,0xe250e23e0f03df02,0x3df0e280e280e250,0x17e04e2df0e280,0x1e85e585de012e01,0x1012e0101120e121,0xe0013df011e010be,0xe180e13b0e150e13,0xe015e01001ae00b0,0x2121eab5e8bab8bb,0x52714dfbd3df2321,0xbd3df0e28280e252,0x4011211201010e2,0x26be03df2baf2554,0x21e53d2dffe2df88,0x80024282f4208f00,0x82820e582550e21e,0xf28882f0e208f0e2,0xfbaf583df1212c2d,0x3dfcafed3dfe03d,0x598f298f52fd3df3,0xfcaf22fbf828fbf2,0x16b122f41f22fd3d,0xb15106b1106b116b,0x6b6b116b110b1810,0x489f06bf5fee2df0,0xdf6b0b880b0b550b,0xf5d2df6b5f2df3f2,0xb3b0b1e53b0b4d2d,0xf0b0e20b0b1e80b0,0x550b550bfbf58598,0x2212e280b0b80b0b,0xe201e20203e25224,0x5e11e26f3df0e282,0x23e55e1021200e2,0x80e202113df2daf2,0xe25afbbaf2dfbb3e,0x280e27e585225250,0x6c212123e842280e,0x3df3e28280e25252,0x112ad3dfbd3df2bd,0xaf25509af0102e12,0xfcf2df8827b06f2e,0x4e58255240407d2d,0xf0e2503df0e28282,0x20204503df202091,0xb09b1e0223e8491f,0xccbcb1c003bdbdb3,0x6124df6cf2dfa2f1,0x2dd3dfcd3dffe2df,0x1e3df42624642a2f,0x1bf9b0e0a0f9e04,0xbe7f0e7f1e0b0f0e,0xb03ff1ff1f3bf1f3,0xf03fcbcb03f53b53,0xdf285f62f0bfaf2d,0x42fc24a03df42bf2,0x27e080b80b45b2df,0xb5190df2190df53b,0xdf8cb2cb8690df23,0x2c24dfeaf24f2690,0xf4be0ed3dfbaf20f,0xb0e0501fe08e2d,0xe01bf0e00b0e080e,0xdf3b52e43b46af0,0x53b53b690df58519,0xe418f0e480e40b4,0xf121280b80b4407f,0x825252c24df06fea,0xdfcaf22cc2df2282,0xfd3df1f2dfcaffd3,0xb1810b1517b17b1,0xfae2df117b117b11,0xe2df07b1107b9e2d,0x7b0b880b0b550b03,0xf9d2df7bb03dffaf,0x7b4603df07bbd2d,0x585ab0df0bf7f8af,0xb0b550b550b221df,0xb80b0b553b0b553,0x2880b0b880b0b80b,0x1ff1f3b01bf2e00e,0x2df03fcbcb03f3bf,0xf2dffcb03dffaf6c,0x3df26c2df5f2df3,0xfe0f5f8f2df2fc4a,0xbf1f3b7af007af19,0x3bf1f3b03ff1f3bc,0xf3b3b5f1f3b3bf1f,0x3fcb03fcb03f5f1,0xe08cb0b03f8cb0b,0x2828252520e41212,0xe3df08f2503df4af,0x517b17b146f2df40,0x117b17b10b1810b1,0xb04041104be2df4,0xb0bf7b0b880b0b55,0xf7f400e404ad2df7,0xb3a1df585e71df0b,0xb80b52e43b450b50,0x21001e282e40b480,0xf206f282820e0525,0x14010410101e03d,0x190df0b1e4010101,0xe450b50b690df585,0xe250e2de080b80b5,0xe280e280e20e050,0xe21afe0ad3df0e24,0x30e531e585225250,0x228f0e280e280e25,0x2527e031e8304f0e,0x413df228f282825,0xdf585171df3b0afe,0x80b80b53b53b491,0xbaa4b04b3e01070e,0x5b1b1b4b14b2b15,0x32b4b0d4b3b2e070,0xd9e04bcb4bed4b3,0x70ed0ed0302b00d0,0xed0d004b3e04b0e0,0x183df16fd13df1e0,0xf3175b0da7a0d5b7,0xbed5b71399f7e73d,0xc4f4b1e05bed1b71,0xd4b332b4b0d4b0d0,0x3df74b0e04bed4be,0xe13df300d00d0b1,0xed0ed01d2df0d2df,0xd5cf0016fd13df00,0xd70d0d7ed3e0d330,0x77eded773373ed3e,0xbc7f975c3df92b22,0x50b02b102b2e0222,0x80b2444b4224b0b5,0x1df2b3b2e03000b8,0xbcb2b321df003b51,0x72b2b033df2b2b72,0xf030030f0e0a13df,0xc2f2b002b4e03040,0xb2bd2f321df511df,0x5b7a707107ee04b4,0x7007005b71b71731,0x7bb0df71e0433df0,0x9d0df7cb737373b,0xe09d0df03bb0df3e,0xdfbb0df0e071e070,0x1133634df2b319d0,0x270b3537c3df3433,0x2b330b383e3f3732,0xdf33b0dc3032b030,0x3cb3521df773711,0xdf3fb332d2df3033,0xdf4b7177521df711,0xb75764f71177734,0xe472020447040227,0x4b00e70b7872270,0x3df7c23df074b34b,0x77bb775af3707063,0xdf7a0df373b7a0df,0xb737730f6c0df7a0,0x336c0df776c0df7c,0x33834df93340f1e7,0xdb0df39b3e73df2b,0xe3447ac2df37eb3,0x302b33bd0df32c32,0x38f0308d2df332b0,0xdfdb0df333b37b33,0xbd0df1e7bd0dfdb0,0x73df033e03303cb3,0x44324f233b35303f,0x4432278c3df23443,0xb3830d3df33447,0x6af38e0123df34e,0x333b53f333b00303,0xb384f0084f53f53f,0x3df733cb384f2e3c,0x13df2e0717f0e3b2,0xf3bdbdb3b183df0d,0xbcb1c7c3df9b9ba2,0xdf3001c0dbbe01cc,0xc00c07afe7f00733,0xbf3b790dfcbf3e01,0xdf3dc33bfcbf3bc,0x310e0cb790dfcb79,0x66283df133934df9,0x3244744af270b353,0xb32bec3df1e30b38,0x2df303030523df32,0x1df38f03067b63ad,0x33ba01df3d11df01,0x1df0e7373011df3,0x6e033cb33d11df3c,0x33df0383df0e13df,0xb53f353f53f3b307,0xd3df3434324f33b3,0xf84fcb3cbcb84f32,0xf02fe0223df9e084,0x33b0e0733df4e06a,0x53f3bcb53f3b53f3,0xcb384f33b53f384f,0xcb3370f33133df33,0x716f4b04bf07384f,0x1c70c737371c7db,0x1c0302b0db01c4e,0x60423df00600700c,0xcdbcbf1cdb331c0,0xb66db7667790dfdb,0x533df766730c31cd,0x1e00c660c7667366,0x4bf0083df0c13df,0xc5dd0f7d0fd0f5c7,0x9f7834df3ec2df75,0x520dfc1f7634df3a,0x1afe0c1fc1f7c77c,0xf5dd0f335d0e04bf,0x7c1fd0f5d520dfd0,0x3520df3c1f75dd0f,0xdf7c1f520df77337,0x1d33df07b07b14c2,0xb574f574f3beb0e4,0x94f03e400f7f43be,0x38f0b94f82c82c0b,0xb260f714df043df0,0x4eb74f7beb1e7b07,0xe33df7b2c7b94f1e,0xb74f74feb7bc3f7b,0x4f7bf7f5e4eb74f7,0x3df7b94f94f7b2c9,0x438fa6f7b243df14,0x94f6deb2c74feb1e,0x3df2e474feb74feb,0x2c94f2c94f1e4f3,0x3223b3b57553b7de,0xb0b87880b722474,0x71df3b23321bfe0,0x3b3b53b7391df585,0xb88772232232327,0x3e052e0993df0087,0x893df2e00b6e044,0xa7b0df17b0dfa13e,0xd0df9196d0df10e0,0xfe0983f1c43df916,0xa7b0df5ba19aa100,0xb1a5ba5b6d0dfa1b,0xf919743df15b9195,0xb0e14b1b5b1b5b77,0x704df14b0200b554,0xb2211414b0e21010,0x114b174b4b70b884,0xf11057f11010114b,0xbb014b4b0e1743d,0x8bab12b13ba112b1,0xb1915b11b0e14b8b,0x591199ab4b114b12,0x94c3df290e4920b5,0x4044909036630b98,0xdf97b1916c3df990,0x912b99b11df99f01,0x907b909010943df,0x9a3bb11dff01df7b,0x111b995b0e914b1a,0x5b2e012e0a5e0100,0xbe15116e0da3df00,0xbaab5b1e103fe00b,0xb1b35e135ba38ba1,0x3df202120200e235,0xe250e250e200e22e,0xe100e2420280e283,0xe182e1211e20e153,0xe80e2753df221e51,0x5851e23fb653df31,0x3883c9f6e235531e,0xb7cbbfeb1e416fe0,0xbbfebbbfebebf6de,0x7e07cebf7cebf5e4,0xbbfeb1e45e04be04,0xebbbfebebf6deb2c,0x2cebf2cebf5e4bbf,0x43e055e0a93df00,0xb0dfa13e01000b6e,0xd0df10e0a9b0df19,0xe53df918d0df9198,0xa13a3102fe0393f1,0x8d0dfa1ba9b0df5b,0x15b3135b1a35baa3,0x1b5b314f313a53df,0x757bb7bb71735b5b,0x70e210104170200b,0x14b110b787221141,0xf11071f11010114b,0xbb011714b0e1a53d,0xab1315ba17bb1310,0x1715b11b0e178b8b,0x7b37b366ab711713,0xe10b38324420b353,0x616191c33db97b92,0x303010c53df31f4f,0xfc11df7b03037b7b,0x7171a335b38bc11d,0x111b335bc11df30e,0xcea0dfeb1e414fe0,0xa0dfebdc0df6deb7,0xdc0df5e4ea0dfebe,0xa14df297cdc0df7c,0x9293df0100300e1,0x28989042920021e5,0x290e25252929210e,0xe2115910e290e29,0x52b763df2931e191,0x9118891e2920e582,0xe3df863df0711070,0xb57553b706bc7f74,0x880b7024743023b0,0x55191910e20b0b87,0x10b9190b12112a51,0x3df320b550b71191,0x70b880b4e2df23c6,0x3df76bb63dfa63df,0x5d61df0ba23a32a1,0xb2570b557091df58,0x80b77223225b3235,0x50e250e2de070b0b,0xdf0e280e280e20e0,0x15e0783df0e2814,0xe21e08de057e017e,0x280e25e585225250,0x9f0e2173df0e280e,0x2828252527e01e8d,0x55e0f63df2073df,0xb1e00b5e057e00b0,0x3bd81df585a61df3,0x3df2e080b80b53b5,0x73df13baa3b1e037,0x7e05b1b1b5b19cf7,0xf2e0573df00f80df,0x3b13ba100fe0490d,0xb1490dfa1baf80df,0x3df0473df5e05b11,0x3b3b575a3b75e008,0x8781b0b721474321,0xdf00f80dfae00b5b,0x2f9e0490df2e0673,0xf3b133106fe042f5,0x3b7490dfa1baf80d,0xf3113131a73b3baa,0xb1b5b795f711873d,0x6e0410e01b75b5b1,0xdf4e01b6e0413e05,0x112e0100573df673,0xdf111b2e10e00e1a,0xe01bbe0a000e1a73,0x2e15ea1ba0e1a111,0x90e11e1b92f2e11b,0x73df21141120b151,0x11224df6110b1811,0x1010441010873df3,0xe18b117b1973df8d,0x8b07b0101e17bab1,0xb7b07b0abab17b8b,0xd18d0e1a3ba3b8ba,0x6e010111b5b1b5b8,0xe122e121a0e150e1,0xe0102fe01b0e180,0xe010e010e010e01,0xe103fe012e010e01,0xf01e1b5e15ea1ba1,0x11b2e1a1a101d73d,0x373df473df10e01b,0x383dff73df05b0a0,0x83df05b01b0aaf10,0x1ba0d5b15ba10d01,0x15b11b1a5ba5beda,0xb5b1b5be9f1283df,0xe0a0e150e16e0201,0x4df0e11b0e180e18,0x17e0273df0e191,0xbe050e015e014e02,0xa51ba121a121e01b,0x1121b121125a5aa5,0x212281b81bccf12,0xe250e200e27e3df2,0x63df2280e283e250,0x182e11e20e153e19,0x80e2a83df221e51e,0xe25227bb983df71e,0xe282e275571e5850,0xdf101e141e178871,0x10e00e1a11011ba3,0x1e1ea3df0e11b2e,0x1e01bde151100110,0x1b0110d83df10a0a,0xe1a1130c83df01b0,0x1b2e13aa31ea1ba0,0x1e0231b1b387f2e1,0x2920e052521e0202,0x3e0110e010092929,0x220e020010102001,0x92b92b98985e01e5,0x3df2212292925825,0xe20202e252e28e,0x11e27f3df0e282e2,0x220e1511743df2e,0xa53df2e182e101e2,0x1e80e2793df221e5,0xe25224bbb393df4b,0x3e842282e27e5850,0x9290e25252929212,0x11591963df9293e2,0x90100e191e1910e2,0x3df0902b593df290,0x2091e2924e5825a3,0x9b228990e8492020,0xb1c003bdbdb3b2e0,0x6593df983df1ccbc,0xa63df763df6424df,0xdf692b83df2b63df,0x63dfe63df9262f14,0xb0f09b00a0f0e0d,0xe01e83df2e0c83df,0xf571dfbdbd2b02b7,0xdfcdcd50b50b891d,0x4242493df297f393,0x40e080b80b46b2df,0xdf2aa0df53b26e0,0xb99c0df20e03b5aa,0xa83df29c0df9cb2c,0xc63df932f2d24df9,0xf2e00b5e040057e0,0xb52e45e027e0d83d,0xb9c0df585aa0df0,0x4693df2e40b450b5,0x3df101e180b80b1e,0x1a0e150e100e19e,0x1211b0e180e102e1,0x43df2e1963df1010,0x53df2e11bbe1a118,0x4b1e1b0e14111eab,0xa0e14114b6bc93df,0x1e1b1e142e15ea1b,0xe20e050e250e2de0,0x3df0e240e280e280,0x208fe015e015e096,0x530e531e5850e252,0x31e83f9f2e282e2,0x18e0a0e150e16e01,0xb14df0e11b0e180e,0x10e016e0563df0e1,0x10e012e011e010e0,0x41102fe010e010e0,0x2e142e15ea1ba0e1,0x1f93b16e0401e1b4,0x9b1f10e03b9a1f1a,0x9e93df1b1f9cb1cb,0x663df9a3f1e24df,0xe043e0a1f0e0eb6e,0x93df0e02c0e0b1f2,0xe45e015e0e8f0e0f,0xb1f8beb8ba1feba2,0xdf2e45b42beb8beb,0xf02b2dab2b1e40a3,0xe0411a1a1011a3d,0x3df14a3df11b11b1,0xe2df104405b0a036,0xdf05a3df05b01b08,0xbaa1f5ba10e41123,0x145b1a5ba5bb1fa1,0x1b5b44143a3df144,0x1c2df2a3df01b5b,0xb1f0e0eba1fa1feb,0xa3dfd93dfb1f2c2c,0xeb0a1f0463df86f7,0xf0b1f02c048e2df4,0xeba2e4223df08a3d,0x1febb1f6deb2ca1f,0xa3df2e45b4a1feba,0x12cb1f2cb1f1e46,0xb2e1a1a11e01011e,0x100112e014e01b11,0x110e010010e0101,0x1b1e01e1b1e11ea7,0x83df213b1512e01a,0xe1753df21411411a,0xb181853df31e1441,0x13e0d83df1012e00,0x10112e010e012e01,0x1008baba335b1331,0x33731b35b3131313,0x3df3bdbdb3b2e067,0xbcb1c653df9b9b98,0x1c0c83dfdb6e01cc,0xf7073e0163e060e0,0x1a5ba5b991df671d,0xe1001b5b1b5b313,0x1120b1517b1de3df,0xb263df31310b1812,0x102e1612b1e12b12,0xe33df0307b313030,0x70e1a335b8b38bab,0x1f0111b335b3ab71,0xf1090df8b3b16e05,0x43e93df13b8b090d,0xab590df1953df341,0xfae0590dfabcb1cb,0xdf2e0f93df00090d,0x5e015e051f5e0590,0xb8b090df5d8b335d,0x2d35d8b3590df8ba,0xdf4e032dab3e3ab3,0x2e1a1a1053df0f43,0xe0100a0afe01b11b,0xb15ba1019f5e05b2,0xb591dfa1ba271df5,0xb12b15b11b1a5ba4,0xa1a13e01b5b1b4b4,0x63df1e01b11b2e1,0xb133106fe0163df0,0x7691dfa1ba371df5,0x71613131a2e0766,0xb076672e0ca3df01,0xe3df1010e2012e05,0x122a0e150e100e1e,0x11b0e180e122010,0x2e12b3df1100e141,0x11b2e12211220e15,0xf12a55a0e13b3df1,0xdf31b881b1211b3d,0x5a51ba21123fb0b3,0xaf1211212123a53a,0x13ba114fe031b830,0xaa1dfa1ba581df3b,0x3df15b11b1a3ba3b,0x101b5b1b5ba5f16b,0x2e121a0e150e16e0,0x103fe01b0e180e12,0x2fe016e012e0100,0x1e1b5e15ea1ba1e1,0x83df3bdbdb3b2e06,0xcbcb1c553df9b9bb,0x1c0e83dfdbbe01c,0x423df3e0162e061e,0xa91df771df423df0,0x2df17b3df1a5ba5b,0x1e1001b5b1b5b7b,0xe150e100e10f3df1,0xb0e180e102e101a0,0xe10121a14df1011,0xe1943df0e1cb3df,0x11b0e11b8e1a0e1a,0xac53df0e1fb3df0e,0xdf2b1e1b0e14111e,0x5ea1ba1e12b7b9b3,0xf1bb3df11e1b46e1,0x1b11b2e1a1a1d43d,0xaa5bc53df1eb3df1,0x1b5bbe2df10e415b,0x6f0c3dfab3df5b1b,0x71df5b1441523dfb,0xa5ba5b0a1dfa1bab,0x5b4414db3df14141,0xb5e05de01b5b1b,0x23b0b57553b700fe,0xb87880b72247432,0x1df0b233205fe00b,0xb50b70b1df585b8,0x887722322323270b,0x2de017e01de0870b,0xe280e20e050e250e,0x3df0e2c14df0e280,0x5225250e202fe035,0xf0e280e280e25e58,0x9e01e8b5f0e24c3d,0x82825252be00b005,0xb9e0253df23c3df2,0x3bea1df585981df3,0x96f5e080b80b53b5,0x893df00180df9e0,0x7e096f6e0380df2e,0x73b3b575180df3b7,0xf878cb0b72347432,0xf333b05fe00b380d,0xf3bcb180df3b180d,0x73b180df7380df5b,0xcb773373cb3380df,0xe1021200e27380df,0x20d3df2025e11e25,0x283e250e250e200e,0x221e500e2420280e,0xc3df31e80e28c3df,0x35531e5851e23fb7,0x7714b13883a7f6e2,0xb757bb734b04b0,0xe470e2704044702,0xdf7bb0770b787227,0x3df7bbbb37070cc3,0xdf373b5a0df0e7ac,0xf4c0df5a0df5a0,0xdf774c0df7cb7377,0xb33191dd1e7334c0,0x6603030ab3df32b2,0x328f230e4320b353,0xb7b3543df1e30b38,0xdfda0df7b0303667,0xdf333b3da0dfcc0,0xdfcc0df30e7373da,0xbf16fe033cb33cc0,0x33b343df443df00c,0xdb3bcb871df3bdb3,0xcdb663b7667b91df,0x35f66ac3df73cb31,0x60c7667366bc3df7,0x83dfd73dfae0cb6,0xe015e0aa3df02fe0,0xa5a3b5b0e0034dfd,0xb2142b44b213b4b5,0x5e00b4b81b81b0b5,0xa1ba281df5b15ba1,0xb11b1a5ba4b7a1df,0x11b5b1b4b4b12b15,0x73dfb73df112b12b,0x510e43df02b1103c,0x12b10b18121120b1,0x3df3220b550b0e23,0xbd03df2ce2df232d,0x134df1d3df30b880,0xb30e533b0b36cffb,0xdf203002d3df3223,0x30b30e830b0b27c2,0x1df0b23320343430,0x230b53ca1df58578,0x3b7f323fc3df2323,0x3e0a00110fe030b8,0xe0234df005b6e044,0x8e03b5b5a5a3b5b0,0xdf0b5b81b81b0b5b,0x4df6d3df4d3df3d3,0xf613dff52df09fd1,0xaf71df5ba10e412b,0xb1a5ba5b4a1dfa1b,0xb44145d3df144145,0xb114b14b11b5b1b5,0x93df24b151071104,0x4b114b181237f110,0x4706b49d3df07711,0xf23ed3df320b550b,0xdfcd3df70b880b98,0x553b7723df76bdd3,0x740e3df3023b0b57,0x87880b700413df24,0x98f2398f31e20b0b,0xb557fbf58598f0b,0xf322fbf323fbf257,0xb7739f45f220e3d,0xb334df6b6b70b0b8,0x6b1483dfa43df6b6,0x2f6beb06b13c2df0,0xb13f1e4193df4ebe,0xbf8f6b9a3df6b2c6,0x2f6be2fe2feb0e46,0x2c13f6bf5f5e4ebe,0xf9c3df6b13f13f6b,0x333df823df6b1e3d,0x3beb5e2f5e2f3beb,0xc0b13f00f5f3e404,0xf9d3df0b13f82c82,0x2df06b01e3dfad3d,0x2ce2febe2f2e428c,0x2febe2feb13f6deb,0xc13f449f5e413f4e,0xcfe010bfe02c13f2,0x80e20e050e250e20,0xf0e2e14df0e280e2,0x25e5850e25220c2d,0xf7e01e8c5f2e282e,0xba3df04fe041a3d,0xb5e0f03df28e023e,0xb0b8e03b91e53b0,0xf96e3df2b0b90e89,0x2c7f9062df2bf14d,0xf585b61df0ba25a5,0x9295b250b50be81d,0xb11f9298e3df25b,0x5abf3b728fe080b8,0xb7234743273b5c57,0x5c0e00bdbf8787c0,0xbf5c7cabf5cabf33,0xbf75cabfabf7dbf5,0x3ae3df3737c3dbfa,0xdbfdbf7cdbf7d5f7,0x13df18e0110fe07,0x5a5a3b5b433df6e0,0x82df4ce3df213b5b,0x5b81b81b0b5b214f,0x61df5b15ba15e00b,0xa5ba5b191dfa1bae,0x2df1de3df15b11b1,0x14b0e11b5b1b5baa,0xbb0114b0e101014b,0x102214b550b12b10,0x4b1221020bcf14b0,0x174b4b74b880b241,0x14b8b8bab12b13ba,0x14b12b1915b11b0e,0x192b0e917b1ab4b1,0x7b91109010cb3df9,0xb24429550b7b090,0x29f696ae3df39989,0x90449040fe3df993,0xa9a3b2a1dfd71df0,0x1e11b995b0e914b1,0x1e2bb0e22e122112,0x252552772e22f3df,0x20bb2fd220e581e5,0xe242f3df229b2828,0x4f41e8223f3df282,0x2e101014b1884bb6,0xb4bbb12b10bb0717,0xb12b15ba1bb4b4bb,0xe154b50b4b8b8ba,0x18b2df4b1915b11b,0xb44b12121211612b,0x983df1184b80bab4,0xbbbb9f393df081f0,0x2f0214df04b14b1b,0xdf7bbaf2df4f3dfa,0xdb3bdb3b0e7bbac3,0xa0fa0fc91df64f0e,0x1ccbcb1c6650b50b,0xb2df3af9b2df9b9b,0x246429b669b1c1ca,0xb80b80bb0fb0f426,0xf20b1512b12b1bbb,0xf4110275f101a83d,0xb10b181441143a3d,0x2f3df020b550b312,0xb0e224f20bb924df,0xb23bb4f3df30b880,0xba0df23b5ba0df53,0xdf585ba0df0b52e4,0x2472f4530b553ac0,0xc0df8cb2cb8ac0df,0xb3455f5e40b1e4a,0xb1514b14b130b0b8,0x1171614b18121124,0xb550b44114db3df4,0x2f3fb24df3f3df20,0x2e476670b880b4af,0xc71df0b2552f33df,0x52e476671a1df585,0xe5f4cb2df1e48282,0xfe00e21e40b47667,0x225252e25250e22a,0x80e280e20e07e585,0x80e240e2714df0e2,0xf0e29f3df0e280e2,0x255214fe03e8ba2d,0xbba1df585681df3b,0xf3df28282553b553,0xb0b80b0bba2df28,0xe21e1b43df2e18,0x53df6e1211e20212,0xe202314df2021e5d,0xdf4b1e80e2bf3df1,0x1e25250e24bbbaf3,0xe283e25e5850e25,0xf2282e2420200e28,0x10dfe01e80e2cf3d,0x252e25250e20efe0,0x280e20e07e585225,0x240e2a14df0e280e,0x2ef3df0e280e280e,0xf01fe03e8ca2df0e,0xf0b255204fe0ca3d,0x550b791df585471d,0xf2df3df28282550b,0xe180b0b80b0bca2d,0xe1211e2021200e25,0xe202114df2021e55,0xdfbb1e80e2004df1,0xe25250e23bfbbe01,0xe283e25e5850e251,0x2282e2420200e280,0xb83df1e80e2204df,0xbbb47f493df0acf0,0x2f0214df0bb1bb1b,0x3dfbbbf2df104dfa,0x33df3bf533dfbbbc,0xe01df0edb3bdb3b5,0xb1c6650b50bd91df,0xc40e9b0064f1ccbc,0x262304df69b661c1,0x8fe0bbbb80b80b9b,0xb3b5080df3b71e42,0x6d3bcb080df3b573,0x80df080df7280df,0xe420e424080df73b,0xb280df878cb0b79,0x280dfcb280df70e0,0xa1a14b14b17280df,0x1071104b2140e141,0xaa5b7114b111b11b,0xdf07df2df10e415b,0xb2bf70bb414df804,0x4df904df75b1b1b5,0xa10e41a23df7bba0,0x1df5b573b5b5a3b7,0x5baa76a1dfa1ba18,0x4145b104210421a7,0xb8781b0b74414414,0x75b5b1b5b70e10b5,0x3b154e11ffe017e0,0xb78b8beb8babeb11,0xe120e1218b7eb8b8,0x71eab70e00b0e18c,0x4b9d4beb4bbb4bbb,0x4b04b171e4693df4,0x4b4b74b2c4bad071,0x718f2e4ebbb9deb7,0x270bb114dfd04df0,0xdfe04df7adbb2cbb,0x9d2e4b23df7bbf04,0x9deb573beb59d3b7,0x7eb9d9d7ad6deb2c,0x40461f240404249d,0x82c0b74461f6e4ad,0xad2cad70e40bad87,0xb151bb11bb117ad,0xbb11265f11793df2,0xb1bb10b1810bb110,0x924df9b220b550bb,0xb0e2113df2daf29b,0x14dfcc3dfbb0b880,0xf52633dfc23dfbb2,0x53b0b6a0df256a0d,0x856a0df0b553b0b5,0x9b2250b50b5c0df5,0x209bb8f220924df0,0x9b25c0df8285c0df,0xe80b0b9bfd2b24df,0x214df4d04df0b0b1,0x4e080b80b49b0bb0,0x1bf9bce05a3df9b,0x1f3b9b3b3030e09b,0xbf2fe1fdb3b9b3be,0x9bcbcbf2f0053b53,0x4df29bf0f9b4f3df,0xf63f249b4004df10,0x9b9bcbcb1c49b420,0x7f69b6f04dfe04df,0x4114df214df9b9b2,0x80b80b49b426246,0x1b2e1a1a12b12b10,0x32106113116111b1,0x3df10e415baa5b0,0x24df635b1b1b5b1,0x6d14df603e23df36,0x1df5b1441933df30,0x36a635a1dfa1ba08,0x14141533b6563b3a,0x3df211e41445f3df,0xb665b3040421045f,0xe1830b6860b335,0xcb2b0df3b1e428fe,0x2b0df631d0dfdb3b,0x33b6563b32b0df36,0xd0df34420e428e45,0xb6860b331d0df661,0xb1517b17b10e0830,0xb116110b18121120,0x1064b3df5b3df117,0xb550b0f53df07b1,0xab0df27bc24df6c2,0xf6124df67b0b880b,0x64607bf23dfd23d,0xb0df0b25524043df,0x556560b221df585a,0x28282553b6563b0b,0x2dcf6c2266f3df2,0xdcf46c024608f3df,0x6860b0b80b660b0b,0x2b3b28fe00e2880b,0xb3bcb881df3bdb3b,0x3b4b4b664bda1dfd,0x2bcb2b1c54b3b656,0x44b264624b4b664b,0xb0b6860b4b4b664b,0xf6e0da3df04fe084,0xf0b255212fe0da3d,0xb4bfa1df585a81d,0x553b6563b4b50b66,0x246224b226228282,0x60b4b886864b44b2,0x13ba12ffe0880b68,0x911dfa1bad01df3b,0x63b3baa3b6a63b3b,0xf6115b11b15a3b65,0xea2dfda2df11224d,0xb65b5b42af214621,0xb6860b5b1b1b5b61,0x919a73df10e081b0,0x1912112a151c43df,0x53df9116ea3df119,0xf0911064eb3df11e,0x24df920b550be53d,0x2b0b880b803df29d,0x7b033df2b6424df6,0xdfc33df06f14df60,0x85c61df0b2552b33,0xb0b556560bf81df5,0xdf229292553b6563,0xf3df021af92267f3,0x60b0b1af4902460d,0x2880b6860b0b80b6,0x3df6163616197b0e,0x67b2b67b906010fb,0xb2b6db0c7b0607b6,0xf626161a665b5660,0xb62b6946424ef3d,0xdf661e11b665b866,0x29fe0200e1040a14,0xdf585f61df3b2552,0x3b3b53b663b3b291,0x226228282553b656,0x6860b49b2246229b,0xe0880b6860b0b88,0x3df69b3df91617b6,0xe67b0bf9b060600c,0xdf6143df06060630,0xb5660b6dbdb0c243,0x4df620e69bdb663,0x660b0c669b464242,0x4460601e6cb660c8,0x667b3df7b6226040,0x60602c3df61c3df9,0xf630e67ba03df9b0,0xebdb0c243df6143d,0xdf6db66ac63bdb66,0x646304df69b66eb2,0x4df60c0c660c69b4,0x627f1e63d6cb6651,0xdf3b13ba114fe026,0xba3b911dfa1bad01,0xf1324df15b11b1a3,0x4fe01b5b1b5b4b2d,0xd3bcb3b0df3b1e41,0xf3b3b0df3b2d0df6,0xdfcb2d0df5e43b0d,0xe40cfe046e0cb2d0,0xdf6d3bcb8b0df3b1,0xb0df3b8b0df3b7d0,0x7d0dfcb7d0df5e48,0xb14410cfe046e0cb,0xbc81dfa1ba961df3,0xb5b41414141a3ba3,0xbeb2bbb2bbb1b5b1,0x2b02be93df3eb9d2,0xa3df40a3df40379f,0xb2b32b2c2bad2e46,0x24df03ebbb9deb32,0x8f424f30bb924df5,0x624df3adbb2cbb41,0x3b3133df3bb724df,0x9d2e49d33beb9d9d,0xd9d3ad6deb2c9deb,0x2cad3401f49d3eb9,0xe4ad1e4adadcb3cb,0x3adad2cad34401f5,0xdf3b1e40cfe046e0,0x3b3c0df6d3bcb4a0,0xf5e44a0df3b4a0df,0x8e0cb3c0dfcb3c0d,0x7e01bf0afe08a3df,0x9b3b733df00733df,0x1f3bcbe1f3be1f3b,0x3be1f3be1f3bf2fe,0xfe1f3b3be1fe1f3b,0x624df9bcbcbf2fe1,0xf9b69f80f9b724df,0xf63f49b924dfa24d,0xfcbf2fcbf2f49b20,0xbf2ff2fcbcbf2ff2,0xf3b88f3b19fe0cbc,0x8f5bf3bcb88f3b88,0x8f88f3b88f88f3ba,0x434dfa8fcbcba8f8,0x8fa8fecfe6f534df,0x16fe0cba8fa8fcba,0xcd0f5cd0f5cd0f5c,0x5cd0f5cc1fd0f5c7,0x4dfc1f7c7cc1fd0f,0xc1ffcff6f934df73,0x7cc1f7c]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_n_8 : 207 = stop_d_8.length := by decide +kernel
def stop_d_9:=[[w41,w2,w0,w1,w3,w4,w5],[w76,w2,w0,w1,w3,w4,w5],[w25,w2,w0,w1,w3,w4,w5],[w28,w2,w0,w1,w3,w4,w5],[w58,w2,w0,w1,w3,w4,w5],[w15,w2,w0,w1,w3,w4,w5],[w40,w2,w0,w1,w3,w4,w5],[w6,w2,w0,w1,w3,w4,w5],[w6,w2,w0,w1,w4,w5],[w10,w2,w0,w1,w3,w4,w5],[w26,w2,w0,w1,w3,w4,w5],[w18,w2,w0,w1,w3,w4,w5],[w57,w2,w0,w1,w3,w4,w5],[w49,w2,w0,w1,w3,w4,w5],[w12,w2,w0,w1,w3,w4,w5],[w32,w2,w0,w1,w3,w4,w5],[w2,w36,w0,w1,w3,w4,w5],[w2,w54,w0,w1,w3,w4,w5],[w2,w0,w30,w1,w3,w4,w5],[w2,w0,w1,w20,w3,w4,w5],[w2,w0,w1,w3,w33,w4,w5],[w2,w0,w1,w3,w7,w4,w5],[w2,w0,w1,w3,w4,w5,w92],[w2,w0,w1,w3,w4,w5,w8],[w2,w0,w1,w3,w4,w5,w22],[w2,w0,w1,w7,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 207) (nx := stop_x_8) (decHints stop_P 2037 [0xd2df63f0048f20f1,0xc70dfa3c10012f18,0x14110f13cac70df1,0xc1b1a0df1ae2df14,0x8f1e01a0df1b4c14,0x10101010122f0e0b,0xa041f1e020f1010,0x1b0dc1032f73f05b,0x15ba160f083f05b0,0x1a0dfa1bac70df5b,0x93f15b11b1a5ba5b,0xdf2e01b5b1b5bfc1,0xb4f3e024f2e0703,0x1e0103df41e03c0e,0x4c0e09e2df8e2df,0x3f16fe0ac0076f0e,0xb4f3bb4f3bb4f3bb,0xfb4f3b76fb4f3bcb,0xbcb76fb4fb4f3bb4,0xa3f86fc8fc3f76fc,0xcb76f76fcb76f76f,0x2ac2df1020110f2,0x96fe0f29d2df4cf,0x5d70df2d70df53c2,0x82a0df258fa6f23c,0xf10e42a0df84c24c,0x121120b151e8f15c,0x550b51f1b6f10b18,0x880b42f2409f420b,0x4252f86f6cff8f0b,0xa0df585d70df0b24,0x6f24242550b550b2,0xb0b80b0bd8f1e4a,0xad2df400b70df418,0xc441301df4410041,0x1df4414c4410e03,0xbaf4415f2df4417,0x10141e04101011e,0x9f104405b0a00101,0x1d3f015f05b01b02,0xa1ba301df5ba10e4,0x145b1a5ba5b701df,0x5b1b5b441405f144,0x3c0e0880dfbe01b,0x80df0e04c0e0cc40,0xe2df0e06f2df0e0a,0xf3b1e45e040cfe0f,0xba80df6d3bcb880d,0x5e4880df3b880df3,0xe4cba80dfcba80df,0xe4e7f404e5f40400,0x3e43c0e434f0e400,0x49f58f4454f0e44c,0x4f34feb39f62ff0f,0xc2c54f1e461f4eb3,0xb45ffce6f59f54f2,0xfd6f2e4eb34f34fe,0x3ff6ffd54f2c2c54,0xc34feb34f2e435fa,0xfeb34feb54f6deb2,0xc54fd8f7e454f434,0xdf0e03c4e02c54f2,0xe040e055f0e0201,0x1f0e04c0e0601df,0xe080f04fe012f0e0,0xb15ba11e05bbe0a3,0xb601dfa1ba201df5,0x169f15b11b1a5ba5,0x55f21b5b1b5b62f,0xc53c20e45b2df11e,0x4c81d20e03c59c29,0xf5facf89f21d84c2,0x11e0bd2dfb9fe0f2,0x10029f1009cf2010,0xb505500101010,0x80b040072f471f4,0x49c299f057f00b0b,0xd5859c0b9c29c49c,0x1d21d41d250b50b1,0x442f2f3f465f21d4,0x9f0070f80b80bd6f,0xe1d1e9ccc72f71fa,0x1e047fd4f81f79f1,0x37f01d01d09c09c,0x1d01d09c09c00dc,0xe9c1d2e9ce3f075f,0xe9f001f27f1e1d1,0x2af90f67f00803df,0xcbcac92f14f4b2df,0x77f89f8cf3c2ebc3,0xe4d4d2df85f419f4,0xbc4e04d4d4c4d4c0,0xd04d0d3f082f0bc0,0xbc0e060f0091f04,0xe3f99f095fc9f0bc,0x92f14f004d04d0,0xe4d1ebc4d6ebcb3f,0xe4d35f52fd9f04f1,0x41e03c0e068f6e01,0x2df1d2df1e0203df,0xe078f0e04c0e02d,0x8e03d2df0e08f2df,0xe078f2e097f0068f,0x3b68f3b01fe022f5,0xf5bf3bcb68f3b68f,0xb78f68f3b68f3b78,0xfe8f0aff9f78fcbc,0xfbe0cb78fcb78f39,0xb70df003c0e0401d,0xe0801df0e04c0e0,0x7e00d2df0e09f2df,0xe0a5f2e00b044e05,0x85401df0b244204f,0x424250b50b801df5,0x43fbe080b80b4242,0xb2df0e040e03c0e0,0x8f0044f0e04c0e0e,0xf2e0c5f0043f7e04,0xf5c02fe041f7e044,0x5c7c43f5c43f5c43,0x5c43f43f5c44f43f,0x44f7c7c44f43f43f,0xf44f45f51fd5f11f,0xf6e07c44f44f7c44,0x3df41e03c0e0e90d,0xea2dfda2df1e030,0xf1e0f90df0e04c0e,0xdcf1af1e0eafaf2d,0x2e0ecf00e90df8e0,0xa0e0b8f5e0f90df,0xdf3b13ba11e05bbe,0xba3bf90dfa1bae90,0x49f1fcf15b11b1a3,0x2df004411b5b1b5b,0xf53c20055f27af8b,0xe03c5b70df2b70d,0xdf84c24c80a0df2,0x2dfab2df6b2df20a,0xca2dfba2df10f2bf,0x5150197f0e0ecf0,0x10b0100b1004140e,0xb050c5f0107b2df,0xb0809cf20cb2df40,0xba24a4282f03af00,0xb0a0df585b70df0,0x2df25b4245b250b5,0xf180b80b61f4249b,0xaf3c2df00c70df20,0xf148fa3c10001f18,0x141416b2df13ca48,0x4c14c1be70df1b5f,0x8c2df2e0e70df1b,0xf1048f148f01080f,0xe70df1a5f0107b2d,0xf1a2f00e70df010,0xdf4c2df05b0a0e02,0xf05b01b037f107c2,0x48f5b15ba191f0d7,0x1a5ba5be70dfa1ba,0xb59f16c2df15b11b,0x1df10fe01b5b1b5,0xc0e09c9c003c0e00,0xf2df0e0501df0e04,0xe042e050087f0e0d,0x1df3b24421e00b6,0x253b53b501df5850,0xfe080b80b4242424,0xdf41e03c0e0a4f10,0xe0bcff82df1e0503,0xde0bc0046f0e04c0,0xf3ba4f3b1e07d2df,0x6fa4f3bcba4f3ba4,0x4fa4f3ba4fa4f3b4,0x5d2df46fcbcb46fa,0xcb46f46ffdf8f5af,0x2df05fe0cb46f46f,0x8bf0e03c08fe08c,0x9bf0e040e06af0e,0xf4f0e0f7f0e04c0e,0xbf5c8bf5c8bf5c00,0x8bf5c9bf5bf5c7c8,0xf9bf7c7c9bf8bf5c,0x9bff0f5cf9af1e2d,0x9f11e2df17c9bf7c,0xf1016b2df20b151f,0x205f119b2df202c6,0xb11f14e2df10b181,0xf2df3e2df020b550,0x24aaf4289f2025f3,0xdf5d2df0b880b65f,0x58f53c204fc3f5e2,0x8f2458f4258f23c5,0xbf70df58558f0b5,0x2d70dfa6f2550b55,0x70df84c24c8f70df,0xdf424f70df20e4f,0xb44a6f27e2df44f7,0xfe047e080b0b80b0,0x1df2e03c0144117,0xdf8beb8b980dfeb1,0x410408beb8beb980,0xc0e0980df0414141,0x52df0e01f2df0e04,0xb980dfab980df00f,0xcb2df40cc0eb1e0a,0x1c2df4c7f4004400,0x2c07da7f4004400,0xeb0cc0073f04c2df,0x9c472f471f400400,0x4c9f008f07d02c04,0xbcc2e43c4cc2e4cc,0xbcceb7d6deb2ccce,0xe47d0e47d40e0cce,0x47d0e409f0e4aaf0,0x2df0e4caf0e44c0e,0x2fe02c7d2c7d4406,0x5c26f5c11fe0a2f0,0xf5bf5c7c26f5c26f,0xf26f5c26f26f5c56,0x7c56f26f2e03c026,0xfcf2df4e2df56f7c,0xe2df0be2df0e6fb6,0xc56f56f07f042e0c,0x2e056f07c56f56f7,0xac0ac2e0c70df04c,0xf03d03d015f03af0,0xc2df4af0083f00d7,0xc0ac0e012fc4f00c,0x5f57f0603df08f0a,0x7d2df003d03d07,0xac92fbc14f92f14f,0x3c0eac3c2eac3d6e,0x18f5e2df1e3dacac,0xde2dfee2dff6f6cf,0x3d417fe0fe4f4daf,0xfcf0e04c0e3d4c4e,0x6f36feb0af69f9af,0x66f2c2c66f1e4eb3,0xd5f93fcf2df6c2df,0xe404fc2df4ec2df4,0x36f36febaa2df400,0xf2c2c66ff3f2e4eb,0x4d9fc8f18f5af66,0x36feb1e4ccf400e4,0xeb36feb66f6deb2c,0xf3e436f2e43c436f,0xc66f2c66f4e47e2d,0xd70df44c2e466f42,0xf0c2df0cc0cc1e04,0x7d07db7f0402c2d,0xcc0cc0032f07c2df,0xf07d07d072f9c71f,0x3ecc44cc95f0603d,0x4faf47d47d1ecc7d,0x1e7d47cf]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
theorem stop_n_9 : 26 = stop_d_9.length := rfl
def stop_d_10:=[[w2,w0,w1,w3,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_10 : LevelN true stop_T 10 stop_d_10 := levelStep_fast (nl := 26) (nx := stop_x_9) (decHints stop_P 43 [0xf1e3c41ffc86f63f,0xf1e4cb8fe0fb3f73,0xf1e3c20f12fc8f83,0x60fdce4f42fc3f93,0x22fc4ff4f32f1e4c,0x3f1e4c1e3c4c6e3c,0x1e4c10fd4fd8fa]) stop_cfg stop_l_9 stop_n_9 rfl (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 11 := lowSearch stop_B stop_l_10 (by decide +kernel)

def T_raw : Nat := 17867036759686329139
def wit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [2, 4]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [6]⟩, ⟨.and, [3, 8]⟩, ⟨.or, [5, 10]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [5, 14]⟩, ⟨.not, [12]⟩, ⟨.or, [7, 16]⟩, ⟨.or, [15, 17]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 13) (p0 := 1) (p1 := 33) (p2 := 41) (p3 := 43) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 11; exact stop_L) h hlt

end PEqualNP.Outside.V_meta_129301__k13

theorem PEqualNP.Outside.V_meta_129301__k13 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867036759686329139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17867036759686329139 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_129301__k13.upper, PEqualNP.Outside.V_meta_129301__k13.lower⟩
