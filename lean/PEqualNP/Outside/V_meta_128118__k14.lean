import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128118__k14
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
def p0 (z:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x z then true else p0 z xs
theorem p0_eq (z:Nat) (l:LN):p0 z l=l.any (Nat.beq · z):=by induction l with | nil=>rfl | cons x xs ih=>unfold p0;cases h:Nat.beq x z<;>simp only [List.any_cons,h,bcf,bct,Bool.false_or,Bool.true_or,ih]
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
def canon (d x:Nat):Nat:=let dx:=Nat.xor d x;bif Nat.blt dx x then dx else x
def u1' (m:Nat):LN->B | []=>false | x::xs=>bif Nat.beq x m then true else u1' m xs
theorem u1'_mem {m:Nat} {P:LN} (h:u1' m P=true):m ∈ P:=by induction P with | nil=>cases h | cons x xs ih=>unfold u1' at h;cases e:Nat.beq x m<;>rw [e] at h;exact .tail _ (ih h);exact (be e)▸.head _
def u1 (d:Nat) (P:LN) (m:Nat):B:=u1' (canon d m) P
def u2 (d:Nat) (P:LN):LN->Nat->Option Nat | [],a=>some a | v::vs,a=>let m:=Nat.land v d;if Nat.beq m 0||Nat.beq m d then u2 d P vs (Nat.add a 1) else if u1 d P m then u2 d P vs a else none
def k7b_2 (k:Nat) (r:LN) (a b z:Nat) (u v:B):u0->B
 | (d,cL,cp,P)=>
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
   if u&& !(ca||u1 d P ma) then false else
   let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
   if v&& !(cb||u1 d P mb) then false else
   let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if cz||u1 d P mz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else (u||ca||u1 d P ma)&&(v||cb||u1 d P mb)&&Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
def u9 (_ :LN) (T:Nat) (c:u0):Prop:=
 ∃ (f:a4->a4) (rt:L a3) (bk:L (f5 a4)),(∀ r,c1 (f r) (m4 c.1)=true)/\¬f9 (q3 f (h8 (m4 T)))/\g4 (rt.map h8) c.2.2.1 bk/\t0 f bk c.2.2.2/\∀ p bk,g4 (rt.map h8) p bk->g2 bk (q3 f (h8 (m4 T)))->c.2.1<=p
theorem v0 {R T c k r a b o u v} (hc:u9 R T c) (h:k7b_2 k r a b (n0 o a b) u v c=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 rcases c with ⟨d,cL,cp,P⟩;obtain ⟨f,rt,bk,dm,nc,hr,hP,lo⟩:=hc;unfold k7b_2 at h;dsimp only at*
 have av:∀ {b' w},t0 f b' P->(u3 d w||u1 d P (Nat.land w d))=true->g2 b' (r9 f w):=fun {b' w} hP' hv=>by
  simp only [u3,bo] at hv;rw [<-t1 dm w]
  rcases hv with (h | h) | h
  · rw [be h];exact .inr (.inl ⟨false,funext fun q=>(n1 (f q) 0).trans (bz _)⟩)
  · rw [be h];exact .inr (.inl ⟨true,funext fun q=>dm q⟩)
  · have hm:=u1'_mem h;unfold canon at hm;dsimp only at hm;cases hb:Nat.blt (Nat.xor d (Nat.land w d)) (Nat.land w d)<;>simp only [hb,bcf,bct] at hm
    · exact hP' _ hm
    · have e:=hP' _ hm;rw [show r9 f (Nat.xor d (Nat.land w d))=f6 (r9 f (Nat.land w d)) from funext fun q=>by have hd:=dm q;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]] at e;have e':=h1 e;rwa [g9] at e'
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
     obtain ⟨⟨a',b'⟩,lt⟩:=h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=by cases u <;> first | (simpa only [bfo,u3] using a') | exact hka rfl
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=by cases v <;> first | (simpa only [bfo,u3] using b') | exact hkb rfl
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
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
def mkCut (u:B) (Z:L SliceD) (c:Nat×L N3):u0:=let s:=Z.getD c.1 (0,0,[],false);(s.1,s.2.1,c.2.length,(r7 u (r8 s.1 s.2.2.1) c.2).map (canon s.1))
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
 have b2':t0 f bk ((r7 true (r8 (Z.getD q.1 (0,0,[],false)).1 (Z.getD q.1 (0,0,[],false)).2.2.1) q.2).map (canon (Z.getD q.1 (0,0,[],false)).1)):=fun v hv=>by
  obtain ⟨x,hx,rfl⟩:=mm.mp hv;unfold canon;dsimp only;cases hb:Nat.blt (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x) x<;>simp only [bcf,bct]
  · exact b2 x hx
  · rw [show r9 f (Nat.xor (Z.getD q.1 (0,0,[],false)).1 x)=f6 (r9 f x) from funext fun r=>by have hd:=dm r;rw [n1] at hd;unfold r9 q3 h8 f6;dsimp only;rw [n1,n1,n4,hd,Bool.true_xor]];exact h1 (b2 x hx)
 exact ⟨f,rt,bk,dm,nc,by simpa only [mkCut,Nat.zero_add] using b1,b2',lo⟩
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
theorem aa9_in {l:L t} {b:L t} {x:t} (hb:b ∈ toC16 l) (hx:x ∈ b):x ∈ l:=by
 have gm:∀ {l:L t} {k a b x},b ∈ aa7 k a l->x ∈ b->x ∈ a\/x ∈ l:=fun {l}=>by
  induction l with
  | nil=>intro _ a _ _ hb hx;unfold aa7 at hb;cases he:a.isEmpty<;>rw [he] at hb;rw [bcf,ms] at hb;exact .inl (mem_reverse.mp (hb▸hx));cases hb
  | cons _ _ ih=>
   intro k _ _ _ hb hx;cases k with
   | zero=>rcases mc.mp hb with rfl | hb;exact .inl (mem_reverse.mp hx);exact (ih hb hx).elim (fun h=>.inr (ms.mp h▸.head _)) (fun h=>.inr (.tail _ h))
   | succ=>exact (ih hb hx).elim (fun h=>(mc.mp h).elim (fun e=>.inr (e▸.head _)) .inl) (fun h=>.inr (.tail _ h))
 rcases gm hb hx with hm | hm;cases hm;exact hm
def toC256 (l:L t):L (L (L t)):=toC16 (toC16 l)
def aa82 (cs:L (L (L t))) (i:Nat):Option t:=match aa8 cs (Nat.div i 16) with | some b=>p5 b (Nat.mod i 16) | none=>none
theorem aa92 {l:L t} {i:Nat} {x:t} (h:aa82 (toC256 l) i=some x):x ∈ l:=by
 unfold aa82 toC256 at h;cases hb:aa8 (toC16 (toC16 l)) (Nat.div i 16) with | none=>rw [hb] at h;cases h | some b=>rw [hb] at h;exact aa9_in (aa9 hb) (p6 h)
abbrev Tabs:=L u0×L y3×L LN×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.kws (t:Tabs):L y3:=t.2.1
def Tabs.perms (t:Tabs):L LN:=t.2.2.1
def Tabs.mts (t:Tabs):LN:=t.2.2.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2.2.2
abbrev q0:=Nat×Nat×Nat×Nat×Nat×L (L u0)×L LN×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,_,n1,nl,_,ps,nx):=c
 bif Nat.blt i n1 then false
 else let d:=Nat.sub i n1;match p5 ps (Nat.div d nl),aa82 nx (Nat.mod d nl) with | some l,some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&(bif l.isEmpty then kd.all (p0 · s) else kd.all (fun w=>p0 (x4 l w) s)) | _,_=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else match rest with
   | []=>none
   | 0::tl=>if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,tl) else none
   | 1::tl=>if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,tl) else none
   | 2::tl=>if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,tl) else none
   | h::tl=>
    let i:=Nat.sub h 3
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.2.2.1 i with
     | some ct=>if k7b_2 c.2.1 pq a b z u v ct then some (some ct,ct0,ct1,ct2,tl) else none
     | none=>none
    else if ab0nx c pq a b z u v i then some (ct0,ct1,ct2,ct3,tl) else none
def ab2 (c:q0) (rl:Nat) (pq:LN) (a b z:Nat) (u v:B) (m:Nat):Option ST->Option ST
 | none=>none
 | some st=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some st
  else ab2s c pq a b z u v st
def ab3 (c:q0) (rl a b z ka kb kR kz:Nat) (pq:LN) (st:ST):Option ST:=
 let m:=Nat.lor kR kz
 ab2 c rl pq a b z false false m (ab2 c rl pq a b z false true (Nat.lor m kb) (ab2 c rl pq a b z true false (Nat.lor m ka) (ab2 c rl pq a b z true true (Nat.lor m (Nat.lor ka kb)) (some st))))
def k7b_1 (c:q0) (rl:Nat) (s:LN) (a b z ka kb kR kz:Nat) (pq:LN):Option ST->Option ST
 | none=>none
 | some st=>if Nat.beq z 0||Nat.beq z m5||p0 z s then some st else ab3 c rl a b z ka kb kR kz pq st
def ab4 (c:q0) (rl:Nat) (s:LN) (x y:N4) (kR:Nat) (p q:LN) (st:ST):Option ST:=
 let (a,ua,va,ka):=x;let (b,ub,vb,kb):=y;let pq:=p++q
 let h:=k7b_1 c rl s a b (Nat.land a b) ka kb kR (Nat.xor (Nat.land ua ub) (Nat.land va vb)) pq (some st)
 let h:=k7b_1 c rl s a b (Nat.lor a b) ka kb kR (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) pq h
 let h:=k7b_1 c rl s a b (Nat.xor a (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) pq h
 k7b_1 c rl s a b (Nat.xor b (Nat.land a b)) ka kb kR (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) pq h
def ab5 (c:q0) (rl:Nat) (s:LN) (x:N4) (p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | y::bs,_::q,_::sfs,pk,st=>
  let sf:=match sfs with | z::_=>z | []=>0
  match ab4 c rl s x y (Nat.lor pk sf) p q st with | none=>none | some st'=>ab5 c rl s x (y.1::p) bs q sfs (Nat.lor pk y.2.2.2) st'
 | _,_,_,_,st=>some st
def ab6 (c:q0) (rl:Nat) (s p:LN):L N4->LN->LN->Nat->ST->Option ST
 | [],_,_,_,st=>some st
 | x::as,_::q,_::sfs,pk,st=>
  match ab5 c rl s x p as q sfs pk st with | none=>none | some st'=>ab6 c rl s (x.1::p) as q sfs (Nat.lor pk x.2.2.2) st'
 | _,_,_,_,st=>some st
def ab7 (bm pn rm:Nat) (P Q:LN) (w:Nat):N4:=let u:=aa0 bm pn w P;let v:=Nat.mul (aa0 1 2 w Q) rm;(w,u,v,Nat.xor u v)
def ab8 (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | some (_,_,_,_,hs')=>some hs' | none=>none
def k7b_0l (c:q0) (i0 i1 i2 i3:Option u0) (T bm pn rm:Nat) (P Q:LN):L LN->LN->B | [],_=>true | s::ss,hs=>match ab8 c i0 i1 i2 i3 T bm pn rm P Q s hs with | none=>false | some hs'=>k7b_0l c i0 i1 i2 i3 T bm pn rm P Q ss hs'
def k7b_0 (c:q0) (T bm pn rm:Nat) (P Q:LN) (Ws:L LN) (hs:LN):B:=
 let cs:=c.2.2.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 n1 nl bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (_ :L (L y4)) (ps:L LN) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,n1,nl,cs,ps,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.perms.all (x6 T)=true/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.perms.all (x6 T)&&t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1.1,h.1.2,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,t.cuts.length+t.kws.length,nx.length,toC16 t.cuts,t.perms,toC256 nx)
def u9o (R:LN) (T:Nat):Option u0->Prop | none=>True | some ct=>u9 R T ct
def stOk (R:LN) (T:Nat) (st:ST):Prop:=u9o R T st.1/\u9o R T st.2.1/\u9o R T st.2.2.1/\u9o R T st.2.2.2.1
theorem k7o_ok {R T ct k r a b o u v} (hc:u9o R T ct) (h:k7o k r a b (n0 o a b) u v ct=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 cases ct with | none=>cases h | some c=>exact v0 (R:=R) hc h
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
theorem ab2x {c rl pq a b z u v m o r} (h:ab2 c rl pq a b z u v m o=some r):∃ st,o=some st/\ab2 c rl pq a b z u v m (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ab4x {c rl s a b z ka kb kR kz pq o r} (h:k7b_1 c rl s a b z ka kb kR kz pq o=some r):∃ st,o=some st/\k7b_1 c rl s a b z ka kb kR kz pq (some st)=some r:=by cases o;cases h;exact ⟨_,rfl,h⟩
theorem ad0nx {R T t k nx r a b o u v hi} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 have ht':=ht rfl;unfold ab0nx q1 at h;dsimp only at h
 cases e2:Nat.blt hi (t.cuts.length+t.kws.length)
 · rw [e2,bcf] at h
   cases hp1:p5 t.perms (Nat.div (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
   | none=>rw [hp1] at h;cases h
   | some l=>cases hn1:aa82 (toC256 nx) (Nat.mod (Nat.sub hi (t.cuts.length+t.kws.length)) nx.length) with
     | none=>rw [hp1,hn1] at h;cases h
     | some sn=>
      rw [hp1,hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
      have ha:∀ x ∈ p1 r a b (n0 o a b) u v,p0 (x4 l x) sn=true:=by cases hel:l.isEmpty<;>rw [hel] at h0;exact ae.mp h0;cases l with | nil=>exact ae.mp h0 | cons=>cases hel
      have sy:=ae.mp ht'.2.1 l (p6 hp1);have l5:∀ j ∈ l,j<5:=by simp only [x6,ba,ae,bl] at sy;exact sy.1
      rw [<-p2];apply x7 l sy
      have nd:(((p1 r a b (n0 o a b) u v).map (x4 l)).map m4).Nodup:=by
       have hg:∀ kr:LN,(kr.map m4).Nodup->((kr.map (x4 l)).map m4).Nodup:=fun kr=>by induction kr with | nil=>exact fun _=>.nil | cons x _ ih=>intro hd;simp only [mp,nc,mm] at hd ⊢;exact ⟨fun ⟨_,⟨y,hy,rfl⟩,he⟩=>hd.1 ⟨y,hy,x5 l l5 he⟩,ih hd.2⟩
       exact hg _ (p2 ..▸nk)
      exact m0 (a0 nd (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨_,w1,rfl⟩:=mm.mp hw;obtain ⟨x,hx,rfl⟩:=mm.mp w1;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
 · rw [e2,bct] at h;cases h
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h
   · split at h <;> first | (cases h;exact ⟨h1,h0,h2,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h2,h0,h1,h3⟩) | cases h
   · split at h <;> first | (cases h;exact ⟨h3,h0,h1,h2⟩) | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
     · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · cases h
   · split at h <;> first | exact k7o_ok h1 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h2 ‹_› | cases h
   · split at h <;> first | exact k7o_ok h3 ‹_› | cases h
   · split at h
     · cases hg:aa8 (toC16 t.cuts) (Nat.sub _ 3) with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
     · split at h <;> first | exact ad0nx ht hn nk ‹_› | cases h
theorem ab2_pres {R T t k nx rl pq a b z u v m st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2 (q1 t k nx) rl pq a b z u v m (some st)=some st'):stOk R T st':=by
 unfold ab2 at h;dsimp only at h;split at h
 · cases h;exact hs
 · exact ab2s_pres ht hs h
theorem k7b1_pres {R T t k nx rl s a b z ka kb kR kz pq st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:k7b_1 (q1 t k nx) rl s a b z ka kb kR kz pq (some st)=some st'):stOk R T st':=by
 unfold k7b_1 at h;dsimp only at h;split at h
 · cases h;exact hs
 · unfold ab3 at h;obtain ⟨_,g3,c4⟩:=ab2x h;obtain ⟨_,g2,c3⟩:=ab2x g3;obtain ⟨_,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
   exact ab2_pres ht (ab2_pres ht (ab2_pres ht (ab2_pres ht hs c1) c2) c3) c4
theorem ab4_pres {R T t k nx rl s x y kR p q st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab4 (q1 t k nx) rl s x y kR p q st=some st'):stOk R T st':=by
 unfold ab4 at h;obtain ⟨_,g3,r4⟩:=ab4x h;obtain ⟨_,g2,r3⟩:=ab4x g3;obtain ⟨_,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 exact k7b1_pres ht (k7b1_pres ht (k7b1_pres ht (k7b1_pres ht hs r1) r2) r3) r4
theorem ad2 {R T t k nx s x y kR o u v p q st ho} (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (ndW:(s.map m4).Nodup) (ho4:o<4) (hpm:(x.1::y.1::(p++q)).Perm s) (hft:(p++q).length+(o8 u+o8 v)<=k) (ha:ac2 t.mts t.xts x) (hb:ac2 t.mts t.xts y) (hkR:ac3 t.mts t.xts kR (p++q)) (hfr:m4 (n0 o x.1 y.1) ∉ s.map m4) (h0:m4 (n0 o x.1 y.1)≠a5) (h1:m4 (n0 o x.1 y.1)≠a6) (hst:stOk R T st) (hpk:ab4 (q1 t k nx) (s.length - 2) s x y kR p q st=some ho):k9 (m4 T) k (o9 (p++q) x.1 y.1 (n0 o x.1 y.1) u v):=by
 rcases x with ⟨a,ua,va,ka⟩;rcases y with ⟨b,ub,vb,kb⟩;dsimp only at*
 have ht':=ht rfl;let z:=n0 o a b;let pq:=p++q;let C:=q1 t k nx;let rl:=s.length - 2
 have ndp:=(hpm.map m4).nodup_iff.mpr ndW;simp only [mp,nc,mc,not_or] at ndp
 have nk:(o9 pq a b z u v).Nodup:=nc.mpr ⟨fun m=>hfr ((hpm.map m4).mem_iff.mp (by rcases h6 m with e | h;exact e▸.head _;rcases h6 h with e | h;exact e▸.tail _ (.head _);exact .tail _ (.tail _ h))),j6 u _ _ (j6 v (m4 b) _ ndp.2.2 ndp.2.1) (by cases v;exact ndp.1.2;simp only [b2,it_,mc,not_or];exact ndp.1)⟩
 have rle:rl=pq.length:=by have:=hpm.length_eq;simp only [lc] at this;dsimp only [rl,pq];omega
 have cbr:∀ {m st' st'' ex},stOk R T st'->ac3 t.mts t.xts m (pq++ex)->((pq++ex).map m4).Perm (o9 pq a b z u v)->ab2 C rl pq a b z u v m (some st')=some st''->k9 (m4 T) k (o9 pq a b z u v):=by
  intro m st' st'' ex hs' hm pm br;unfold ab2 at br
  cases hc:Nat.blt C.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m C.1)
  · simp only [hc,bf,↓reduceIte] at br
    exact ab2s_ok ht hn nk hs' br
  · simp only [bo,bn] at hc;rcases hc with sz | km
    · rw [bl] at sz;simp only [Nat.add_eq] at sz;dsimp only [C,q1,rl,pq] at rle sz;omega
    · exact m0 pm (aa6 ht'.2.2.1 ht'.2.2.2 hm.1 km hm.2)
 have chk:∀ (uz vz:Nat) {st1 st2},stOk R T st1->uz<2^(t.mts.length*t.xts.length)->vz<2^(t.mts.length*t.xts.length)->(∀ i j (_ :i<t.mts.length) (_ :j<t.xts.length),uz.testBit (i*t.xts.length+j)=z.testBit t.mts[i]/\vz.testBit (i*t.xts.length+j)=z.testBit t.xts[j])->k7b_1 C rl s a b z ka kb kR (Nat.xor uz vz) pq (some st1)=some st2->k9 (m4 T) k (o9 pq a b z u v):=by
  intro uz vz st1 st2 hs1 huz hvz hzb h4
  have ns:(Nat.beq z 0||Nat.beq z m5||p0 z s)=false:=by
   cases h:Nat.beq z 0||Nat.beq z m5||p0 z s;rfl
   simp only [bo] at h;rcases h with (e0 | ef) | hs'
   · exact False.elim (h0 (by change m4 z=_;rw [be e0];rfl))
   · exact False.elim (h1 (by change m4 z=_;rw [be ef];exact c6 fun r=>by rw [n1,c3];revert r;decide+kernel))
   · obtain ⟨y,hy,e⟩:=an.mp ((p0_eq ..).symm.trans hs');exact False.elim (hfr (by change m4 z ∈ _;rw [<-be e];exact m3m hy))
  unfold k7b_1 at h4;rw [ns] at h4;simp only [bf,↓reduceIte] at h4
  have kz:ac3 t.mts t.xts (Nat.xor uz vz) [z]:=⟨Nat.xor_lt_two_pow huz hvz,fun i j hi hj w hw hm=>by rw [ms] at hw;subst hw;obtain ⟨eu,ev⟩:=hzb i j hi hj;rw [n4,eu,ev] at hm;revert hm;cases z.testBit t.mts[i]<;>cases z.testBit t.xts[j]<;>decide⟩
  have ep:∀ u v,((pq++z::b2 u a (b2 v b [])).map m4).Perm (o9 pq a b z u v):=fun u v=>by rw [map_append];refine perm_append_comm.trans ?_;cases u<;>cases v<;>exact .refl _
  obtain ⟨s3,g3,c4⟩:=ab2x h4;obtain ⟨s2,g2,c3⟩:=ab2x g3;obtain ⟨s1,g1,c2⟩:=ab2x g2;obtain ⟨_,e1,c1⟩:=ab2x g1;cases e1
  have hs1':=ab2_pres ht hs1 c1;have hs2':=ab2_pres ht hs1' c2;have hs3':=ab2_pres ht hs2' c3
  cases u<;>cases v
  · exact cbr hs3' (ac4 hkR kz) (ep false false) c4
  · exact cbr hs2' (by have h:=ac4 (ac4 hkR kz) (ac5 hb);rwa [append_assoc] at h) (ep false true) c3
  · exact cbr hs1' (by have h:=ac4 (ac4 hkR kz) (ac5 ha);rwa [append_assoc] at h) (ep true false) c2
  · exact cbr hs1 (by have h:=ac4 (ac4 hkR kz) (ac4 (ac5 ha) (ac5 hb));rwa [append_assoc] at h) (ep true true) c1
 obtain ⟨s3,g3,r4⟩:=ab4x hpk;obtain ⟨s2,g2,r3⟩:=ab4x g3;obtain ⟨s1,g1,r2⟩:=ab4x g2;obtain ⟨_,e1,r1⟩:=ab4x g1;cases e1
 have hr1:=k7b1_pres ht hst r1;have hr2:=k7b1_pres ht hr1 r2;have hr3:=k7b1_pres ht hr2 r3
 have au:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).1;have av:=fun i j hi hj=>(ha.2.2.2.2 i j hi hj).2.1
 have bu:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).1;have bv:=fun i j hi hj=>(hb.2.2.2.2 i j hi hj).2.1
 dsimp only at au av bu bv
 rcases b4 ho4 with rfl | rfl | rfl | rfl
 · exact chk (Nat.land ua ub) (Nat.land va vb) hst (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj=>by change _ =(Nat.land a b).testBit _/\_ =(Nat.land a b).testBit _;simp only [n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r1
 · exact chk (Nat.lor ua ub) (Nat.lor va vb) hr1 (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj=>by change _ =(Nat.lor a b).testBit _/\_ =(Nat.lor a b).testBit _;simp only [n3,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj,and_self]) r2
 · exact chk (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb)) hr2 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha.2.1) (fun i j hi hj=>by change _ =(Nat.xor a (Nat.land a b)).testBit _/\_ =(Nat.xor a (Nat.land a b)).testBit _;simp only [z3,n4,n2,au i j hi hj,bu i j hi hj,av i j hi hj,bv i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r3
 · exact chk (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va)) hr3 (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) hb.2.1) (fun i j hi hj=>by change _ =(Nat.xor b (Nat.land a b)).testBit _/\_ =(Nat.xor b (Nat.land a b)).testBit _;simp only [z3,n4,n2,bu i j hi hj,au i j hi hj,bv i j hi hj,av i j hi hj];exact ⟨by cases a.testBit t.mts[i]<;>cases b.testBit t.mts[i]<;>rfl,by cases a.testBit t.xts[j]<;>cases b.testBit t.xts[j]<;>rfl⟩) r4
def ac9 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
def ac8 (R:LN) (T:Nat) (c:q0) (rl:Nat) (s P Q l:LN) (x y:N4):Prop:=∃ p b k h r,stOk R T h/\(x.1::y.1::(p++b)).Perm l/\ac3 P Q k (p++b)/\ab4 c rl s x y k p b h=some r
theorem ab1n (l:L N4):ab1 l≠[]:=by cases l with | nil=>decide | cons _ tl=>unfold ab1;cases ab1 tl<;>exact cons_ne_nil _ _
theorem ad3 {R T t k nx} {rl:Nat} {s P Q:LN} {x:N4} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab5 (q1 t k nx) rl s x p ws ww (ab1 ws) pk st=some ho->stOk R T ho/\∀ w ∈ ws,ac9 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x w:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ hst _ _ _ hgo;unfold ab5 at hgo;cases hgo;exact ⟨hst,fun _ hw=>(by cases hw)⟩
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab5 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases pe:ab4 (q1 t k nx) rl s x hd (Nat.lor pk sf) p q st with | none=>rw [pe] at hgo;cases hgo | some st'=>
     rw [pe] at hgo;dsimp only at hgo
     have hst':=ab4_pres ht hst pe
     obtain ⟨hho,ihw⟩:=ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo)
     refine ⟨hho,fun w hw=>?_⟩
     rcases mc.mp hw with rfl | hw
     · exact ⟨p,q,Nat.lor pk sf,st,st',hst,by rw [hq,mp];exact perm_middle.symm,by rw [hq];exact ac4 hkP (by simpa only [st1,headD_cons] using ac7 P Q tl htl),pe⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=ihw w hw
       exact ⟨a,b,k',h1,h2,hh1,p'.trans (by rw [mp];exact perm_middle.symm),k'',e'⟩
theorem ad4 {R T t k nx} {rl:Nat} {s P Q:LN} (ht:TabsP true R T t):∀ (ws:L N4) (ww p:LN) (pk:Nat) (st ho:ST),stOk R T st->ww=ws.map Prod.fst->(∀ z ∈ ws,ac2 P Q z)->ac3 P Q pk p->ab6 (q1 t k nx) rl s p ws ww (ab1 ws) pk st=some ho->∀ x ∈ ws,∀ y ∈ ws,x.1≠y.1->ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) x y\/ac8 R T (q1 t k nx) rl s P Q (p++ws.map Prod.fst) y x:=fun ws=>by
 induction ws with
 | nil=>intro _ _ _ _ _ _ _ _ _ _ _ hx;cases hx
 | cons hd tl ih=>
  intro ww p pk st ho hst hw1 hws hkP hgo x hx y hy e;cases ww with | nil=>cases hw1 | cons _ q=>
   have hq:=(cons.inj hw1).2;have htl:∀ z ∈ tl,ac2 P Q z:=fun z hz=>hws z (.tail _ hz);unfold ab6 at hgo
   cases st1:ab1 tl with | nil=>exact False.elim (ab1n tl st1) | cons sf sfs=>
    rw [show ab1 (hd::tl)=Nat.lor hd.2.2.2 sf::sf::sfs by unfold ab1;rw [st1]] at hgo;dsimp only at hgo
    cases bk0:ab5 (q1 t k nx) rl s hd p tl q (sf::sfs) pk st with | none=>rw [bk0] at hgo;cases hgo | some st'=>
     rw [bk0] at hgo;dsimp only at hgo;have bk:ab5 (q1 t k nx) rl s hd p tl q (ab1 tl) pk st=some st':=st1▸bk0
     obtain ⟨hst',hbk⟩:=ad3 ht tl q p pk st st' hst hq htl hkP bk
     have hm:((hd.1::p)++tl.map Prod.fst).Perm (p++(hd::tl).map Prod.fst):=by rw [mp];exact perm_middle.symm
     rcases mc.mp hx with rfl | hx'<;>rcases mc.mp hy with rfl | hy'
     · exact absurd rfl e
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk y hy';exact .inl ⟨a,b,k',h1,h2,hh1,(Perm.cons x.1 p').trans hm,k'',e'⟩
     · obtain ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩:=hbk x hx';exact .inr ⟨a,b,k',h1,h2,hh1,(Perm.cons y.1 p').trans hm,k'',e'⟩
     · exact (ih q (hd.1::p) (Nat.lor pk hd.2.2.2) st' ho hst' hq htl (ac6 (hws hd (.head _)) hkP) (st1▸hgo) x hx' y hy' e).imp (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩) (fun ⟨a,b,k',h1,h2,hh1,p',k'',e'⟩=>⟨a,b,k',h1,h2,hh1,p'.trans hm,k'',e'⟩)
theorem b2p {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 u a (b2 v b r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact .cons _ (.cons _ h)
theorem b2s {t} {u v:B} {a b:t} {r1 r2:L t} (h:r1.Perm r2):(b2 v b (b2 u a r1)).Perm (b2 u a (b2 v b r2)):=by cases u<;>cases v;exact h;exact .cons _ h;exact .cons _ h;exact (Perm.swap _ _ _).trans (.cons _ (.cons _ h))
theorem ad5 {R T E t k nx i0 i1 i2 i3 s hs ho} (hB:baseOK T R E=true) (ht:TabsP true R T t) (hn:∀ sx ∈ nx,k9 (m4 T) k (sx.map m4)) (hi0:u9o R T i0) (hi1:u9o R T i1) (hi2:u9o R T i2) (hi3:u9o R T i3) (h:ab8 (q1 t k nx) i0 i1 i2 i3 T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) s hs=some ho):k9 (m4 T) (k+1) (s.map m4):=by
 have b:=o3 hB;unfold ab8 at h;dsimp only at h
 cases pr:p7 s&& !(p0 T s)
 · simp only [pr,bnf,↓reduceIte] at h;cases h
 · simp only [pr,bnt,bf,↓reduceIte] at h;simp only [ba,bn] at pr
   obtain ⟨pw,lt⟩:=p8 pr.1;have ndW:(s.map m4).Nodup:=a2 (pw.imp Nat.ne_of_lt) fun x hx y hy=>o0 (lt x hx) (lt y hy)
   have Tm:m4 T ∉ s.map m4:=fun m=>by obtain ⟨x,hx,e⟩:=mm.mp m;have xt:=o0 (lt x hx) b.1 e;subst xt;have:p0 x s=true:=(p0_eq ..).trans (an.mpr ⟨x,hx,Nat.beq_refl x⟩);rw [pr.2] at this;cases this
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
    have go:∀ {x1 x2:N4} {d' u' v' pW bW kR h1 h2},d'<4->x1 ∈ wi->x2 ∈ wi->m4 (n0 d' x1.1 x2.1)=a8 d (m4 a) (m4 c)->(b2 u' (m4 x1.1) (b2 v' (m4 x2.1) ((pW++bW).map m4))).Perm (b2 u (m4 a) (b2 v (m4 c) r'))->(x1.1::x2.1::(pW++bW)).Perm s->r'.Perm ((pW++bW).map m4)->o8 u'+o8 v'=o8 u+o8 v->ac3 t.mts t.xts kR (pW++bW)->stOk R T h1->ab4 (q1 t k nx) (s.length - 2) s x1 x2 kR pW bW h1=some h2->False:=fun {x1 x2 d' u' v' pW bW kR h1 h2} hd' hx1 hx2 hW hbp hpm hrp hj hkR hh1 hpk=>by
     have ft:(pW++bW).length+(o8 u'+o8 v')<=k:=by have l1:=hrp.length_eq;rw [length_map] at l1;cases u<;>cases v<;>simp only [b2,o8,bf,bct,bcf,it_,if_,lc,l1] at hl hj ⊢<;>omega
     exact m0 (by unfold o9;rw [hW];exact .cons _ hbp) (ad2 ht hn ndW hd' hpm ft (hwi x1 hx1) (hwi x2 hx2) hkR (hW▸fr) (hW▸hpr.1) (hW▸hpr.2) hh1 hpk) k' (by omega) tl
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (i0,i1,i2,i3,hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 ht (k:=k) (nx:=nx) (rl:=s.length - 2) wi s [] 0 (i0,i1,i2,i3,hs) ho' ⟨hi0,hi1,hi2,hi3⟩ fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hh1,hpm,hkR,hpk⟩
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (ea▸ec▸hpm.map m4).symm))
      exact go (u':=u) (v':=v) hd hxa hxc (by rw [ea,ec,n7]) (by rw [ea,ec];exact b2p rp.symm) hpm rp rfl hkR hh1 hpk
    · rw [fst,nil_append] at hpm;have rp:r'.Perm ((pW++bW).map m4):=Perm.cons_inv (Perm.cons_inv (hp.trans (((Perm.swap _ _ _).trans (ea▸ec▸hpm)).map m4).symm))
      exact go (d':=b1 d) (u':=v) (v':=u) (by rcases b4 hd with rfl | rfl | rfl | rfl<;>decide) hxc hxa (by rw [ea,ec,n7];exact (b5 hd _ _).symm) (by rw [ea,ec];exact b2s rp.symm) hpm rp (Nat.add_comm ..) hkR hh1 hpk
def ad7 (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq n1 (Nat.add t.cuts.length t.kws.length)&&Nat.beq M t.mts.length&&Nat.beq N t.xts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 n1 bm M N pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (ks:L (L y4)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\n1=t.cuts.length+t.kws.length/\M=t.mts.length/\N=t.xts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts/\ks=toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 bm M N pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 n1 bm M N pn rm am P Q=true):DagCfg u R T E t n0 n1 bm M N pn rm am P Q (toC16 t.cuts) (toC16 (t.kws.map mkKwM)):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,hM⟩,hN⟩,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be h1,be hM,be hN,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 n1 nl bm M N pn rm am P Q cs ks nx} (hs:LN) (hC:DagCfg u R T E t n0 n1 bm M N pn rm am P Q cs ks) (hI:LevelN u T k nt) (hnl:nl=nt.length) (hnx:nx=toC256 nt) (h:ab9 u T k n0 n1 nl bm pn rm am P Q cs ks t.perms nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,e1,_,_,epn,ebm,erm,eam,eP,eQ,ecs,eks⟩:=hC
 subst e0 e1 epn ebm erm eam eP eQ ecs eks hnl hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
 have hi:∀ i,u9o R T (aa8 (toC16 t.cuts) i):=aa8_u9o (ht rfl).1
 have lp:∀ (Ws:L LN) hs,k7b_0l (q1 t k nt) (aa8 (toC16 t.cuts) 0) (aa8 (toC16 t.cuts) 1) (aa8 (toC16 t.cuts) 2) (aa8 (toC16 t.cuts) 3) T (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (z7 t.xts.length t.mts.length) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)) Ws hs=true->∀ st ∈ Ws,k9 (m4 T) (k+1) (st.map m4):=fun Ws=>by
  induction Ws with
  | nil=>intro _ _ _ h;cases h
  | cons s _ ih=>intro hs hl st hst;unfold k7b_0l at hl;cases h1:ab8 (q1 t k nt) _ _ _ _ T _ _ _ _ _ s hs with | none=>rw [h1] at hl;cases hl | some hs'=>rw [h1] at hl;exact (mc.mp hst).elim (·▸ad5 hB ht (hI rfl) (hi 0) (hi 1) (hi 2) (hi 3) h1) (ih hs' hl st)
 exact lp Wp hs h
def ad8 (cs:L LN) (i:Nat):Nat:=match aa8 cs i with | some v=>v | none=>0
def ae0 (v:Nat):Nat->LN->LN | 0,a=>a | n+1,a=>ae0 v n (v::a)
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

namespace Packed
def bt (v i:Nat):Bool:=Nat.testBit v i
abbrev BS:=Nat×Nat×List Nat
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+512,ws)
def adv (s:BS) (n:Nat):BS:=(s.1>>>n,s.2.1-n,s.2.2)
def rH (c:Nat→Nat×Nat):Nat→Nat→BS→List Nat→List Nat
 | 0,_,_,a=>a.reverse
 | n+1,f,inp,a=>
  let s:=rf inp;let p:=c s.1;let b:=s.1>>>p.2
  if p.1=65536 then rH c n f (adv s (p.2+14)) ((b&&&16383)::a)
  else if p.1=65537 then rH c n (f+1) (adv s p.2) (f::a)
  else if p.1=65538 then rH c n f (adv s (p.2+4)) (ae0 (a.headD 0) ((b&&&15)+4) a)
  else if p.1=65539 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::a)
  else if p.1=65540 then let h:=a.headD 0;rH c n f (adv s p.2) (h::h::h::a)
  else if p.1=65541 then rH c n f (adv s (p.2+4)) ((f-1-(b&&&15))::a)
  else if p.1=65542 then rH c n f (adv s (p.2+7)) ((f-1-(b&&&127))::a)
  else if p.1=65543 then rH c n f (adv s (p.2+10)) ((f-1-(b&&&1023))::a)
  else if p.1=65544 then rH c n (f+2) (adv s p.2) ((f+1)::f::a)
  else rH c n f (adv s p.2) (p.1::a)
def hints (c:Nat→Nat×Nat) (o f:Nat) (d:List Nat):List Nat:=rH c o f (0,0,d) []
def rSt (ws:List (List Nat)) (w:Nat):Nat→BS→List Nat→List Nat×BS
 | 0,st,a=>(a.reverse,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→BS→List (List Nat)
 | 0,_=>[]
 | n+1,st=>let s:=rf st;let p:=rSt ws w ((s.1>>>nw)&&&15) (adv s (nw+4)) [];gW (mW rs s.1) p.1::rSs rs ws w nw n p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n (0,0,d)
end Packed
open Packed
abbrev LA:=@LevelN_append
set_option maxRecDepth 20000 in
def g_bank:List (List Nat):=[[0xcccc0000cccc0000,0xcc00cc00cc00cc00,0xffff000000000000,0xfaf0faf0faf0faf0,0xcc00cc00cc00cc,0x3300ff003300ff00,0xcccccccccccc,0xcccccccc00000000,0x5f005f005f005f00,0xf000f000f000f00,0xa0a0a0a0a0a0a0a0,0xaa00aa00aa00aa00,0xc0c0c0c0c0c0c0c,0xf000f000f000f000,0xaa00aa00aa00aa,0x8888888888888888],[0xcccc0000cccc,0xff000000ff000000,0x5500550055005500,0xff000000ff0000,0xffaaffaaffaaffaa,0x3030f0f03030f0f0,0xf300f300f300f300,0x5555000055550000,0xc8c0c8c0c8c0c8c0,0xfcf0fcf0fcf0fcf0,0xf0f00000f0f00000,0xffccff00ffccff00,0xcc000000cc000000,0x4444444444444444,0x30f030f030f030f0,0xaaaa0000aaaa0000],[0xff00ff0000000000,0xff00ff00000000,0xffffff00ffffff00,0x5555555500000000,0xff00ff00,0xffffffffaaaaaaaa,0xff000000ff00,0xf000f0f0f000f0f0,0x3300330033003300,0xffccffccffccffcc,0xf000f000f000f0,0xff33ff3300000000,0xf00ff000f00ff00,0x4c004c004c004c00,0xf0f00000f0f0,0xffffffffff00ff00],[0x4c4c4c4c4c4c4c4c,0xfcfcfcfcfcfcfcfc,0xcccccccc,0xcc00cccccc00cccc,0xffccffccff00ff00,0x5f5f00005f5f0000,0xcccc00cccccc00cc,0xcc0ccc0ccc0ccc0c,0xc0c0c0c0c0c0c0c0,0xfaf0faf000000000,0xccc0ccc0ccc0ccc,0x5050505050505050,0xa0a0f0f0a0a0f0f0,0x3333333300000000,0xfff0fff0fff0fff0,0xcccccc00cccccc00],[0xc0ccc0ccc0ccc0cc,0x80cc80cc80cc80cc,0x33003300ff00ff00,0x33ff000033ff0000,0xaaaaaaaa,0xb0b0f0f0b0b0f0f0,0xaaaaaaaa00000000,0xfcfcf0f0fcfcf0f0,0xf0c0f0c0f0c0f0c,0xffaaffaa,0xf0fff0f0f0fff0f0,0x8800880088008800,0xc0ccccc0c0ccccc,0x88cc88cc88cc88cc,0xffffffffaa00aa00,0x55ff55ff00000000],[0xcccc000000000000,0xcccc0c0ccccc0c0c,0xa0f0a0f0a0f0a0f0,0xcf000f00cf000f00,0xc000c000c000c000,0xfaf00000faf00000,0x8888000088880000,0xffffffff00cc00cc,0x44cc44cc44cc44cc,0xffccffcc00000000,0xc00cc000c00cc00,0x7777777700000000,0xb0f0b0f0b0f0b0f0,0xfaf2faf2faf2faf2,0xaaaaaaaaffaaffaa,0x7700ff007700ff00],[0x5500ff005500ff00,0xff88ff88ff88ff88,0xfcccf000fcccf000,0xf0f00000f0f0000,0xff003300ff003300,0xfc00fc00fc00fc00,0x7700770077007700,0x4f004f004f004f00,0xfff0ff00fff0ff00,0xf3003300f3003300,0x4444000044440000,0xffaaffaa00000000,0x4c4c00004c4c0000,0xb0b0b0b0b0b0b0b0,0xc0cc00ccc0cc00cc,0xfcfc0000fcfc0000],[0xaa00aa00ff00ff00,0xff00ffccff00ffcc,0xc000c000c000c00,0x373f373f00000000,0xeeeeeeeeeeeeeeee,0xccfc00f0ccfc00f0,0x5f000f005f000f00,0xfcf0cc00fcf0cc00,0xf2f2f2f2f2f2f2f2,0x80ccc0cc80ccc0cc,0x4f000f004f000f00,0x5f0000005f000000,0xcf00cf00cf00cf00,0x4400440044004400,0xcc88cc88cc88cc88,0x2222222222222222],[0xfc00f000fc00f000,0xcff0c0c0cff0c0c,0xaa22aa22aa22aa22,0x55aa55aa55aa55aa,0x22222222aaaaaaaa,0xff00fff0ff00fff0,0xc8c0c8c000000000,0xffffffff88888888,0xcccccccc88888888,0xffffcc00ffffcc00,0x33cc33cc33cc33cc,0xff0cff0cff0cff0c,0xfff00000fff00000,0xccff0000ccff0000,0xff00ffff00ff00,0xffffffffcccccccc],[0xcc000000cc00,0xc8c0c8c0c8c0,0xaaff0000aaff0000,0x55ff000055ff0000,0xcfcc0f00cfcc0f00,0xfffff0f0fffff0f0,0xff00ff00aa00aa00,0xaa00aa00aaaaaaaa,0x80cccccc80cccccc,0xfaf0faf0faf0,0x3333ffff00000000,0xcccccccc00cc00cc,0xffaaffaaaaaaaaaa,0xeeeeeeeeaaaaaaaa,0xaaffaaaaaaffaaaa,0xc8c00000c8c00000],[0x50f050f00000000,0xb300ff00b300ff00,0xa0eca0eca0eca0ec,0xfcf00000fcf00000,0xbb00bb00bb00bb00,0xff00ff00ff00ff0,0x3330fff03330fff0,0xaaeeaaeeaaeeaaee,0xa0ff0000a0ff0000,0xccc0c0c0ccc0c0c,0xff000f00ff000f00,0xf3f30000f3f30000,0xeecceecceecceecc,0xcc00cccccccccc,0xcc00cc00000000,0x88cc000088cc0000],[0x8888cccc8888cccc,0x4c4c0c0c4c4c0c0c,0xaa00ff00aa00ff00,0x222a222a222a222a,0x3700370037003700,0xff33ff33ff00ff00,0xff00ff00ffaaffaa,0xf0f0f0f0c0c0c0c,0xccffccff00000000,0xff30fff0ff30fff0,0xf0f030f0f0f030f0,0x5f00ff005f00ff00,0xffa0ffa0ffa0ffa0,0xfaf0323032303230,0xcccccccccc00cc00,0xb3a0ffa0b3a0ffa0],[0xcccccc00cccccc,0xccc0cc00ccc0cc00,0xbb00ff00bb00ff00,0xfff00000fff0,0xeeaaeeaaeeaaeeaa,0xffccffccffcc,0x55555555aaaaaaaa,0xa0a0a0a0a0a0a0a,0x4444cccc4444cccc,0xf0f03030f0f03030,0x5544554455445544,0xfaf0faf0,0xdddddddd00000000,0xff55ff55ff00ff00,0xfc0cfc0cfc0cfc0c,0xfc00fcfcfc00fcfc],[0x88cc00cc88cc00cc,0xf030f030f030f030,0xf0f0f000f0f0f000,0xa0a00000a0a00000,0xff22ff22ff22ff22,0xaa88aa88aa88aa88,0x33223322ffaaffaa,0x3030303030303030,0x4c0c4c0c4c0c4c0c,0xaf00af00af00af00,0xf0ff0000f0ff0000,0xcc000000cc0000,0xff44ff44ff44ff44,0xeecceeccaa00aa00,0x88888888aaaaaaaa,0x88888888cccccccc],[0x5fff00005fff0000,0x3300f3003300f300,0x8c8c8c8c8c8c8c8c,0xa2a2a2a2a2a2a2a2,0x3333000033330000,0xffaaff00ffaaff00,0xcccc040c040c040c,0x33333333cccccccc,0xffff330033003300,0xffff000000ff0000,0xaaffaaffaaaaaaaa,0xff55ff5500000000,0xaa00aaaaaaaaaa,0xfafafafafafafafa,0xc000c0c0c000c0c,0x5050f0f05050f0f0],[0xf0f000f0f0f000f0,0x88aa00aa88aa00aa,0xfaf2faf200000000,0xff00ff0088008800,0x4444444400000000,0xffff000033330000,0xffff0000aaaa0000,0xcc00cc00cccccccc,0xa0a0ececa0a0ecec,0xf030f0f0f030f0f0,0xcc000c00cc000c00,0xcc00ff00cc00ff00,0xaa00aaaaaa00aaaa,0xa000a000a000a000,0xffffaaaaffffaaaa,0x22aa22aa22aa22aa],[0x5555555500440044,0xff88ff8888888888,0xaaaaaaaa00aa00aa,0xcc00cc0000000000,0xb030f0f0b030f0f0,0x33ffcc0033ffcc00,0x30f0f0f030f0f0f0,0x8080cccc8080cccc,0xcc00fcf0cc00fcf0,0x8800cccc8800cccc,0x3cf03cf03cf03cf0,0xcccc000ccccc000c,0x4c000c004c000c00,0xcff00000cff0000,0x77ff000077ff0000,0xf3f0fff0f3f0fff0],[0xff00f000ff00f0,0x50f050f050f050f0,0x5050000050500000,0x88888888ff88ff88,0xffff222222222222,0xff00ff0055005500,0x88008800880088,0xbb00bb00ff00ff00,0xffaaffaaff00ff00,0xaaaaaaaaaa00aa00,0x5454545454545454,0xccc0cc00ccc0cc,0x5f0013005f001300,0xf0fc00ccf0fc00cc,0xa0ffa0a0a0ffa0a0,0xa000f0f0a000f0f0],[0xb300f300b300f300,0x8800cc008800cc00,0xf00cf000f00cf00,0xff30ff30ff30ff30,0xffcc0000ffcc0000,0xf0fcf0fcf0fcf0fc,0x5d0c5d0c5d0c5d0c,0x5000500050005000,0xc0c00000c0c00000,0xf3f0f3f0f3f0f3f0,0xc0f000f0c0f000f0,0xaaaa0000aaaa,0xcc00cc00cc00,0xffbbffbbaaaaaaaa,0xff44ff44ff00ff00,0xffffffff00aa00aa],[0x5555555555005500,0x33ff33ff00000000,0xcccccccc44444444,0xff00ff00cc00cc,0x8888888800000000,0x1300130013001300,0x5f00dfcc5f00dfcc,0x5dff00005dff0000,0xcc0000cccc0000cc,0xccffcc00ccffcc00,0x70f070f070f070f0,0xc0ccc0c0c0ccc0c,0xbbaaffaabbaaffaa,0xff00f000ff00f000,0xccc0ccc0ccc0ccc0,0xaeaeaeaeaeaeaeae],[0x5550555055505550,0x373fffff00000000,0xffffffffc8c0c8c0,0x40c040c040c040c,0x3230323032303230,0x444444444444,0xff00330033003300,0xff33ff33aa22aa22,0xffccffccff88ff88,0xff00ff00aaaaaaaa,0xeeeeeeee00000000,0x3322332233223322,0xcc44cc44cc44cc44,0xff00ff00aa00aa,0xcc00cc00cc,0xff00ff0033003300],[0xfc30fcf0fc30fcf0,0x4c00cccc4c00cccc,0x7f0033007f003300,0x4ccc00cc4ccc00cc,0xb300b300b300b300,0xfcfcfcf0fcfcfcf0,0xffff5f00ffff5f00,0xa000ff00a000ff00,0x33ff330033ff3300,0xcc00ccc0cc00ccc0,0xa0a0ffa0a0a0ffa0,0xb3a0b3a0b3a0b3a0,0x44cc000044cc0000,0xb0f030f0b0f030f0,0xfff00000fff0000,0x5d5d00005d5d0000],[0x5d005d005d005d00,0x3000f0003000f00,0x8888008888880088,0xcfcf0000cfcf0000,0xf0c0f0c0f0c0f0c0,0x3000f0003000f000,0xf0c0f000f0c0f000,0x7070f0f07070f0f0,0xfcf0fcfcfcf0fcfc,0xa0aaa0aaa0aaa0aa,0xc0ccc0c0c0ccc0c0,0xeeeeaaaaeeeeaaaa,0x3230faf0faf0faf0,0x372a372a372a372a,0xc8c0c8c0cccccccc,0xccccccccc8c0c8c0],[0xbbbbbbbbaaaaaaaa,0xffcc000000000000,0x88aa88aa00aa00aa,0x888888888888,0xaa00aa00000000,0x55005500ff00ff00,0x55dd55dd00cc00cc,0xffff0000ff000000,0xaaaaaaaaeeeeeeee,0xff00ff00ffccffcc,0x7030f0f07030f0f0,0xfc00fcf0fc00fcf0,0x5f005f4c5f005f4c,0x4c0000004c000000,0xffff0000ffff00,0xdfccdfccdfccdfcc],[0x5f4c5f005f4c5f00,0xa0f000f0a0f000f0,0x5d5d0c0c5d5d0c0c,0xfcc0fcc0fcc0fcc,0xb0a0f0a0b0a0f0a0,0x8a8a0a0a8a8a0a0a,0x3f00ff003f00ff00,0x300ff000300ff00,0xafaf0000afaf0000,0xa000aaaaaaaaa,0xffcc33cc33cc33cc,0xeeeeeeeeeeee,0x44cc44cc44cc,0xcccccccc88008800,0xfaf0faf0c8c0c8c0,0xc8c0c8c0faf0faf0],[0xaaaaeeeeeeeeeeee,0xffccffccaa88aa88,0xcccc000088880000,0x33cc33ccff00ff00,0xaa88aa88aa00aa00,0xff88ff8800000000,0xff88ff88,0xffccffcc,0xcceeccee00aa00aa,0x44004400440044,0xbbbbbbbb00000000,0xaaaaaaaa22222222,0x44444444cccccccc,0xecececececececec,0xfcfc30f0fcfc30f0,0x5f00fff05f00fff0],[0xb3ff0000b3ff0000,0x4c4c4c004c4c4c00,0x4c4c004c4c4c004c,0x13005f0013005f00,0x4ccc00004ccc0000,0x5f5f5f005f5f5f00,0x80cc00cc80cc00cc,0x4c00cc004c00cc00,0xfffff300fffff300,0xa000f000a000f000,0x33ccff0033ccff00,0xf3f03300f3f03300,0x30f0303030f03030,0xbabafafababafafa,0x4c4ccccc4c4ccccc,0x8800888888008888],[0x4c004c004c004c,0x5f0000005f00,0xfcfc0000fcfc,0xffff3300ffff3300,0x4400cc004400cc00,0xc00ff000c00ff00,0xffff0c0cffff0c0c,0xff330000ff330000,0xf0fff000f0fff000,0xcf000000cf000000,0x30ff000030ff0000,0x30ff303030ff3030,0xbbff0000bbff0000,0x33f033f033f033f0,0xa0aa00aaa0aa00aa,0x8888080888880808],[0xfcccfcfcfcccfcfc,0x7744ff007744ff00,0xaafaaafaaafaaafa,0xaa0aaa0aaa0aaa0a,0xfcfcccccfcfccccc,0xccffccccccffcccc,0xbbbb0000bbbb0000,0xffffccccffffcccc,0x3f003f003f003f00,0xaaa0aaa0aaa0aaa0,0xf0f0fcfcf0f0fcfc,0xfefeaaaafefeaaaa,0x40ccccccccccccc,0xeecceecc00000000,0x44cc44cc00000000,0xfaf0000000000000],[0x55aa55aa00000000,0xff55ff55aa00aa00,0xaa00aaffaaffaa,0xcccccccc00880088,0xddccddcc55005500,0xffccffcc00cc00cc,0xbbaabbaaffaaffaa,0xeeeeeeee,0x22222222ff22ff22,0xccff000000000000,0xcc88cc8800000000,0x7733773300000000,0xff22ff22ffaaffaa,0xaaaaaaaa88888888,0x22222222aa22aa22,0x55005500000000],[0xffff000055550000,0xfcf030f0fcf030f0,0x7f30fff07f30fff0,0x7530f5f07530f5f0,0x4c004c4c4c004c4c,0x5c005c005c005c00,0x4ccc0c0c4ccc0c0c,0x5d000c005d000c00,0x3fff00003fff0000,0x5d0000005d000000,0x88cccccc88cccccc,0xf3c0f300f3c0f300,0x8ccc8ccc8ccc8ccc,0x4000400040004000,0xbafabafabafabafa,0x8800000088000000],[0x7700f7007700f700,0xa000a0a0a000a0a0,0xff0cffccff0cffcc,0xb000f000b000f000,0x4f440f004f440f00,0xf0c0f000f0c0f00,0xc00cc00cc00cc00c,0xaf00ff00af00ff00,0xfc00fc00fc00fc,0xffff3030ffff3030,0xffcc0000ffcc,0xff00cc00ff00cc,0xff33ff00ff33ff00,0x8c008c008c008c00,0xccccc0c0ccccc0c0,0xffa0fff0ffa0fff0],[0x5f550f005f550f00,0xfffcff00fffcff00,0x5100510051005100,0xaa000000aa000000,0xf3f3f300f3f3f300,0xc0cff0c0c0cff0c,0xf0000000f0000000,0xafaaffaaafaaffaa,0xcc0c0000cc0c0000,0xc000c0c0c000c0c0,0xccfcccfcccfcccfc,0x7777000077770000,0x55cc55cc55cc55cc,0x5544ffcc5544ffcc,0xaaaa2222aaaa2222,0x6666666666666666],[0xbbaabbaabbaabbaa,0x88aa88aa88aa88aa,0xcdcf050f00000000,0x40c040c00000000,0x50fffff00000000,0xfbf3333300000000,0xffff000088880000,0xfff2fff2,0xeecceecceecc,0xaa00eecceecceecc,0x880088ffaaffaa,0xcc88cc88cc88,0xaaaaaaaaff00ff00,0xf0c0f0c0f080f08,0xffffffff000c000c,0xcccc000000cc0000],[0xf8f0f8f0f8f0f8f0,0x88008800ff00ff00,0xff88ff88ff00ff00,0xff77ff77ff00ff00,0xcc88cc8888888888,0xff22ff2200000000,0xdddd000000000000,0xffddffddff00ff00,0xfffffffffaf0faf0,0xfaf0faf0f0f0f0f0,0x5555555544444444,0x3333333322222222,0xff33ff3300cc00cc,0xff00ffccffccffcc,0x66666666aaaaaaaa,0xee00ee00aa00aa],[0xaa00aa00ee00ee,0x88888888cc88cc88,0xccccccccffccffcc,0xaaffaaff00000000,0xffffffffcc00cc00,0xcc00cc,0xf4f4f4f4f4f4f4f4,0xc8c8c8c8c8c8c8c8,0x3232323232323232,0x7c30fcf07c30fcf0,0xb3b0ffb0b3b0ffb0,0xcccc4c00cccc4c00,0xb3f0fff0b3f0fff0,0xb000f000b000f0,0xcccc80cccccc80cc,0x8000cc008000cc00],[0xa0a0eca0a0a0eca0,0xb3ffa0a0b3ffa0a0,0xa0f00000a0f00000,0x5f0f00005f0f0000,0xa8fca0f0a8fca0f0,0x4c0ccc0c4c0ccc0c,0x4f00cf004f00cf00,0xffa00000ffa00000,0x4ccc0ccc4ccc0ccc,0x70f030f070f030f0,0xaeff0000aeff0000,0x3f0cff0c3f0cff0c,0xb0f00000b0f00000,0x4f0f00004f0f0000,0x4f00ff004f00ff00,0x7f007f007f007f00],[0x8800aaaa8800aaaa,0xfcf0fc30fcf0fc30,0x5f50ff005f50ff00,0x4ccc4c4c4ccc4c4c,0xcc00cc0ccc00cc0c,0xffb0fff0ffb0fff0,0xa0b0a0f0a0b0a0f0,0xc00cccc0c00cccc,0x8c8ccccc8c8ccccc,0x8f008f008f008f00,0x88ff000088ff0000,0x4c4c00004c4c,0xff00cc00ff00cc00,0x4c005f004c005f00,0x5c5c5c5c5c5c5c5c,0xaa00eeccaa00eecc],[0xaaee00ccaaee00cc,0x7755ff007755ff00,0xccc00000ccc0000,0xfc000000fc000000,0xfcfcfc00fcfcfc00,0xf3fff300f3fff300,0xa200a200a200a200,0xf3000000f3000000,0x5500000055000000,0x4ccc4ccc4ccc4ccc,0xccccccc0ccccccc,0xf0f0c000f0f0c000,0xc000f0f0c000f0f0,0xf3ff0000f3ff0000,0x33ffff0033ffff00,0x8888880088888800],[0xaa88aa00aa88aa00,0xcfccffcccfccffcc,0xa0e0a0e0a0e0a0e0,0x3000f0f03000f0f0,0x3333f0f03333f0f0,0xf000f0c0f000f0c0,0xf00cfcc0f00cfcc,0xc00cc000c00cc,0xc0c0ccc0c0c0ccc,0x5544550055445500,0x5f5500005f550000,0xfc00cc00fc00cc00,0xaeaeeeeeaeaeeeee,0xa2a22222a2a22222,0x4400444444004444,0x7070707070707070],[0x5500ddcc5500ddcc,0xddccffccddccffcc,0xf000ff00f000ff00,0xc0c0ccccc0c0cccc,0xff0fff00ff0fff00,0xaaaaeeeeaaaaeeee,0xc000c000c000c,0xafaaafaaafaaafaa,0xafafaaaaafafaaaa,0xa0a0aaaaa0a0aaaa,0xf0f0f000f0f0f00,0xeeaacc00eeaacc00,0xe0e0a0a0e0e0a0a,0x5450545054505450,0xa8a0a8a0a8a0a8a0,0xf8f8f8f8f8f8f8f8],[0xdd88dd88dd88dd88,0xee44ee44ee44ee44,0xfafa0000fafa0000,0xff00ffaaff00ffaa,0xee00ee00ee00ee,0xf0f0a0a0f0f0a0a,0xffffa0a0ffffa0a0,0x50a050affaaffaa,0x3230323000000000,0xfaf2faf2faf2,0xcccccccc040c040c,0xfaf0faf032303230,0xc8c0c8c0,0xfbf3fbf300000000,0xcdcfcdcf00000000,0x3230faf03230faf0],[0x40ccccc040ccccc,0xaaccaaccaaccaacc,0xf2f0f2f0faf0faf0,0xbb33bb33aa00aa00,0xffff332233223322,0x7733773355005500,0xffccffccff44ff44,0xffccffcc55445544,0xcc00ccaaeeaaee,0xfaf20000faf20000,0xff77ff7700000000,0xdddddddd88888888,0xffbbffbb00000000,0x88008800cccccccc,0xaa00aa00eecceecc,0x55ff55ff00aa00aa],[0xcccccccc00440044,0x33aa33aaffaaffaa,0xcceeccee00000000,0xccff000000ff0000,0xddccddccddccddcc,0xff33ff33ff22ff22,0xcc00cc44cc44cc,0x504050405040504,0x44cc44cc00cc00cc,0xddddddddcccccccc,0x55dd55dd00000000,0xcc00ccff00ff00,0xaaaa222222222222,0xee00ee00aa00aa00,0xaa22aa22aaaaaaaa,0xffccffcccccccccc],[0xcccc00cccccc,0x3333333333003300,0x88888888aa88aa88,0xdd00dd00dd00dd00,0xffffffff44444444,0xaa00aa0000000000,0xff00ff00cc00cc00,0xffffffff33003300,0x5500550000000000,0xcc00cc00ff00ff00,0x2a2a2a2a2a2a2a2a,0xa8a8a8a8a8a8a8a8,0x80cccc0080cccc00,0x4c0000cc4c0000cc,0xb3ccb3ccb3ccb3cc,0x5f105f505f105f50],[0xcc4ccc0ccc4ccc0c,0xb0ffb0b0b0ffb0b0,0xff4cff00ff4cff00,0xff00b300ff00b300,0xffff4c00ffff4c00,0xb3ffb300b3ffb300,0xa0ffff00a0ffff00,0xdfcc5f00dfcc5f00,0x5f5f4c005f5f4c00,0x30c030c030c030c0,0x8fcc0f008fcc0f00,0x7730fff07730fff0,0xcc80ccc0cc80ccc0,0xff4cff0cff4cff0c,0x4cff00004cff0000,0x8000c0008000c000],[0x8c0ccc0c8c0ccc0c,0xa200f300a200f300,0x75f530f075f530f0,0xa2ff0000a2ff0000,0xa2ffa2a2a2ffa2a2,0x3300ff0c3300ff0c,0xf3f0f300f3f0f300,0x4fff00004fff0000,0x7fff00007fff0000,0x5ddd00005ddd0000,0x330033f0330033f0,0xcfcc0fcccfcc0fcc,0xa0ec00cca0ec00cc,0xb3b0fff0b3b0fff0,0xc3f00ff0c3f00ff0,0x8a000a008a000a00],[0xb0f0f0f0b0f0f0f0,0xc0c0c0ccc0c0c0cc,0xae00ee00ae00ee00,0x5d00dd005d00dd00,0x8c88cc888c88cc88,0x4c44cc444c44cc44,0xb0f0b0b0b0f0b0b0,0x80f080f080f080f0,0x8080f0f08080f0f0,0x4f4f00004f4f0000,0x4400ff004400ff00,0x7744ff447744ff44,0xcc80cc80cc80cc80,0x5f004c005f004c00,0xa0ffa0f0a0ffa0f0,0x7300ff007300ff00],[0x4040cccc4040cccc,0x5000ff005000ff00,0x7350ff507350ff50,0x8c0c8c0c8c0c8c0c,0xaa00faf0aa00faf0,0xaaf0aaf0aaf0aaf0,0x80c080c080c080c0,0x88cc080c88cc080c,0x4400cccc4400cccc,0x5000f0f05000f0f0,0x5d0c00005d0c0000,0x5f0f55005f0f5500,0xaaffa0f0aaffa0f0,0x5500f5f05500f5f0,0x5d0cddcc5d0cddcc,0x8c8c0c0c8c8c0c0c],[0x5000f0005000f000,0xbbaaff00bbaaff00,0xaafa00f0aafa00f0,0x8080c0c08080c0c0,0xa0ecf0fca0ecf0fc,0x50f000f050f000f0,0xa8a0fcf0a8a0fcf0,0xaaa0fff0aaa0fff0,0x55f500f055f500f0,0xfcfcf000fcfcf000,0xfcfc00f0fcfc00f0,0xc0cfcfc0c0cfcfc,0xfcfc0c0cfcfc0c0c,0xfffffc00fffffc00,0xfc000000fc00,0x3ff000003ff0000],[0xfcfc00fcfcfc00fc,0xff0c0c0cff0c0c0c,0xff000c00ff000c00,0xff000c00ff000c,0xfff3ff00fff3ff00,0xf300ffccf300ffcc,0xf300f3f0f300f3f0,0xf3000000f300,0xcc0c0c0ccc0c0c0c,0xf300f3c0f300f3c0,0x5c0c5c0c5c0c5c0c,0xb000b000b000b000,0x8000800080008000,0xaeeeaeeeaeeeaeee,0xa222a222a222a222,0xc0000000c0000000],[0x3fcc3fcc3fcc3fcc,0x5450000054500000,0x33f0fff033f0fff0,0x8822882288228822,0xffc0ff00ffc0ff00,0xccc00cc0ccc00cc,0x30fcf0fc30fcf0fc,0x33ccffcc33ccffcc,0xfcfff000fcfff000,0xccff00f0ccff00f0,0x5400500054005000,0xccccff00ccccff00,0x7050f0507050f050,0xfccc0000fccc0000,0xccfc0000ccfc0000,0x33f3000033f30000],[0x4544050045440500,0x7000f0007000f000,0x80f000f080f000f0,0xbb88ff00bb88ff00,0xfc00f000fc00f0,0xf0f0fcf0f0f0fcf0,0xbbbafffabbbafffa,0x8808880888088808,0x4404440444044404,0xa0a0e0e0a0a0e0e0,0xcc00cc00cc00cc0,0xc0c00cc0c0c00cc,0xccc00000ccc00000,0x300330003003300,0xc0f0c0c0c0f0c0c,0x3033303030333030],[0x8c8c00008c8c0000,0x5050dcdc5050dcdc,0x5454fcfc5454fcfc,0x5550fff05550fff0,0xc000c000c000c0,0xf300ff00f300ff00,0x8a008a008a008a00,0xfcccfcccfcccfccc,0xcc00c000cc00c000,0x33ff30f033ff30f0,0xf0cffcc0f0cffcc,0xf0fcf0f0f0fcf0f0,0xf0f0f000f0f0f0,0xf000f0c0f000f0c,0xf3f3f0f0f3f3f0f0,0xf00fff00f00fff0],[0x5550000055500000,0xf0ff0f00f0ff0f0,0xc0c00000c0c0000,0xf0000000f0000,0xfff0f0f0fff0f0f0,0xf0f0fff0f0f0fff0,0xee00eeeeee00eeee,0x5450fcf05450fcf0,0x5544000055440000,0xeeaa0000eeaa0000,0xaabb0000aabb0000,0xeeee0000eeee0000,0xffffaa00ffffaa00,0xff00aa00ff00aa,0xeeeecccceeeecccc,0xaaafaaaaaaafaaaa],[0xfa00fa00fa00fa,0xfafaf0f0fafaf0f0,0xf0f0fafaf0f0fafa,0xf5f5f0f0f5f5f0f0,0x2222aaaa2222aaaa,0xaaaaa0a0aaaaa0a0,0xffa0ffaaffa0ffaa,0x373f373f22002200,0x222a222aaaaaaaaa,0x37003700ff00ff00,0x40ccccc00000000,0xfaf2323232323232,0xfafafaf2faf2faf2,0xff88ff8800880088,0x88888888ffaaffaa,0x50c050c050c050c],[0x40c040ccccccccc,0x32303230faf0faf0,0x50f050f040c040c,0x3333333332303230,0xff33ff33aa00aa00,0xaa00aa00ffaaffaa,0x55ff55ff00cc00cc,0x55aa55aa,0xffaa332233223322,0xaa00aaff00ff00,0xffbbffbb00aa00aa,0x3300ffccff00ff00,0xaa22aa22ff00ff00,0xffffffff0a080a08,0xaaaaeeaaeeaaeeaa,0xfafaf2f2f2f2f2f2],[0xffaabbaabbaabbaa,0xff88ff88aaaaaaaa,0xf2f2f2f2faf2faf2,0x77ff77ff00000000,0x7722772277227722,0x7777777777007700,0x88ff88ff88888888,0x44ee44ee44ee44ee,0xfff2fff2fff2fff2,0xd000d000d000d00,0xff22ff22,0x22002200ff00ff00,0xdddddddddd00dd00,0xff44ff4444444444,0x44ff44ff44444444,0xeecceecc],[0x44cc44cc,0xffff0000aa000000,0xfefcfefcfefcfefc,0x22002200aa00aa00,0x55ff55ff44cc44cc,0x55ff55ff55005500,0x33aa33aa33aa33aa,0xccaaccaaccaaccaa,0xccddccdd00000000,0xcc88cc88cccccccc,0xcc88cc88ffaaffaa,0x22002200aa00aa,0xff55ff55cc44cc44,0x33bb33bb00aa00aa,0xd0c0d0c0d0c0d0c,0x8888888844444444],[0x33ff33ff22aa22aa,0xccffccff88aa88aa,0x3300330077007700,0xcc00cc00eeaaeeaa,0x33003300bbaabbaa,0xdd00dd00cc00cc,0xdd55dd55cc00cc00,0xccffccffcc00cc00,0x5577557700000000,0xa080a080a080a08,0x220022aaaaaaaa,0xff77ff7700440044,0xffffffffaa22aa22,0xffff000000cc0000,0x880088aaaaaaaa,0x22002200aaaaaaaa],[0x77007700ff00ff00,0xbb88bb88ff00ff00,0xdd00dd0055005500,0x22aa22aaaaaaaaaa,0xff55ff55ff44ff44,0xf000f000c000c00,0xf000f000c000c,0xaa00aa00ee00ee00,0xaa00aa00aa88aa88,0xaa00aa88aa88aa,0xbb00bb00aa00aa,0xff88ff88ffaaffaa,0xaa88aa8888888888,0xcc00cccc00cc00,0xcc00cc0000cc00cc,0xaa00aaaa00aa00],[0x8888888800880088,0xee00ee00ee00ee00,0xffffffff22222222,0x44ff44ff00000000,0xcccccccccc88cc88,0xcceecceecceeccee,0xcc44cc4400000000,0x880088cccccccc,0xcc00cc00880088,0x33333333aaaaaaaa,0xccccccccaaaaaaaa,0xcccccccceeeeeeee,0x88008800cc00cc,0xeeaaeeaa00000000,0xcc00ccffccffcc,0xffcc0000ff000000],[0x33333333ff00ff00,0xccccccccff00ff00,0xccffccffcccccccc,0x33003300000000,0xffffffff55005500,0xd0d0d0d0d0d0d0d0,0xeaeaeaeaeaeaeaea,0x800cc00c800cc00c,0x3300ff003300ff0,0x804cc00c804cc00c,0x7cf030f07cf030f0,0xb3ffcc00b3ffcc00,0x7cfc30f07cfc30f0,0x7cf03cf07cf03cf0,0x4ff00ff04ff00ff0,0x4fb00ff04fb00ff0],[0x8ff88ff88ff88ff8,0x4f4c4f004f4c4f00,0x4c00fcf04c00fcf0,0x4cff4c004cff4c00,0xb3ff1300b3ff1300,0x80ccdfcc80ccdfcc,0x13cc13cc13cc13cc,0xdfcc00ccdfcc00cc,0xecffec00ecffec00,0x80ccffcc80ccffcc,0x5fcc00cc5fcc00cc,0xecffcc00ecffcc00,0x5c00fcfc5c00fcfc,0xb3ff3300b3ff3300,0x4c00ccc04c00ccc0,0x80ff000080ff0000],[0x8000cccc8000cccc,0x5c005c5c5c005c5c,0xb3ecb3ecb3ecb3ec,0xb3ffb3a0b3ffb3a0,0x4c5f4c004c5f4c00,0xb380ff00b380ff00,0x4cfc00f04cfc00f0,0x77ffff0077ffff00,0x77ccff0077ccff00,0x4cff4c0c4cff4c0c,0x88cc000c88cc000c,0xffb30000ffb30000,0x4c000c0c4c000c0c,0x5fcc0fcc5fcc0fcc,0x80ccc0c080ccc0c0,0x57000f0057000f00],[0x3fffc0003fffc00,0xfc0000fcfc0000fc,0xa2ffa200a2ffa200,0x51ff510051ff5100,0xcfff3000cfff300,0x77f0770077f07700,0x770077f0770077f0,0xbcf0bcf0bcf0bcf0,0x3cf0fcf03cf0fcf0,0xbefabefabefabefa,0xab00ff00ab00ff00,0xacf0acf0acf0acf0,0xaca0fcf0aca0fcf0,0x77ffcc0077ffcc00,0x880022aa880022aa,0x33f0ff0033f0ff00],[0x5f00df005f00df00,0x5c50cc005c50cc00,0xaca0cc00aca0cc00,0xa0a0b0f0a0a0b0f0,0xb300b3a0b300b3a0,0x7700fff07700fff0,0x77000f0077000f00,0x47000f0047000f00,0x4f4c0f004f4c0f00,0xc4ccc0ccc4ccc0cc,0x8088c0cc8088c0cc,0xacfca0f0acfca0f0,0x44ccc4cc44ccc4cc,0x88ccc8cc88ccc8cc,0x8888c8cc8888c8cc,0x5ff500005ff50000],[0x4c40cc004c40cc00,0xf30c33ccf30c33cc,0x8ccccccc8ccccccc,0xc3cc33ccc3cc33cc,0x7f00ff007f00ff00,0x8800008888000088,0x3cf03c3c3cf03c3c,0x88ff80f088ff80f0,0x7700f7f07700f7f0,0x7f000f007f000f00,0x8f88ff888f88ff88,0x4f0000004f000000,0xb0ff0000b0ff0000,0xb0fcb0fcb0fcb0fc,0xb000f0f0b000f0f0,0x4f44ff444f44ff44],[0x4c0000004c00,0xff00ff4cff00ff4c,0x4c00ff004c00ff00,0x4c4c4c004c4c4c,0xd0c0d0c0d0c0d0c0,0xdfcc0000dfcc0000,0xdfcc0000dfcc,0xffff1300ffff1300,0xecff0000ecff0000,0xffff80ccffff80cc,0x7f3300007f330000,0xa0fca0fca0fca0fc,0x7f307f307f307f30,0xa0ff80cca0ff80cc,0x7f335f007f335f00,0x5f0050005f005000],[0x5f105f105f105f10,0x5f1300005f130000,0xa0ffa0eca0ffa0ec,0x5f135f005f135f00,0xa0ecececa0ececec,0x8c00cccc8c00cccc,0x8ccc00cc8ccc00cc,0x73ff000073ff0000,0x5f50ff505f50ff50,0x8c8c8c008c8c8c00,0x8c8c008c8c8c008c,0x8c008c8c8c008c8c,0x4fcf00004fcf0000,0x8c0ccccc8c0ccccc,0xba30faf0ba30faf0,0xae0ceeccae0ceecc],[0x88cc80c088cc80c0,0x4c0c00004c0c0000,0xb3f30000b3f30000,0x4c0ccccc4c0ccccc,0xecfca0f0ecfca0f0,0x8ccc0c0c8ccc0c0c,0xa2f30000a2f30000,0xa8f0a8f0a8f0a8f0,0x77ff550077ff5500,0x88cc880088cc8800,0x880088cc880088cc,0x7300f3007300f300,0x8ccc0ccc8ccc0ccc,0xddcc0000ddcc0000,0xa8fc00fca8fc00fc,0x5d0cff0c5d0cff0c],[0xddccff00ddccff00,0x7733ff007733ff00,0x5400fc005400fc00,0x5100f3005100f300,0xbabaf0f0babaf0f0,0x5544ff005544ff00,0x7f003f007f003f00,0x4c000c004c000c,0xeca0fcf0eca0fcf0,0xa0fff0f0a0fff0f0,0xae0cff0cae0cff0c,0x5d550c005d550c00,0xa8a8f0f0a8a8f0f0,0xaa88ff00aa88ff00,0x4c440c004c440c00,0xa0aaf0f0a0aaf0f0],[0xc00fc000c00fc00,0xf3000300f3000300,0xfcf0fc00fcf0fc00,0xfc000c00fc000c00,0x300f3000300f300,0x57ff000057ff0000,0x5700ff005700ff00,0xa800a8a8a800a8a8,0xcff0c000cff0c00,0xf3ff00ccf3ff00cc,0x3c3cfcfc3c3cfcfc,0xac0cac0cac0cac0c,0x5d0c0c0c5d0c0c0c,0xfcfcfc0cfcfcfc0c,0xaeffaeaeaeffaeae,0xa200a2a2a200a2a2],[0xfc0cfcfcfc0cfcfc,0x70f0000070f00000,0x8000f0f08000f0f0,0xb8f0b8f0b8f0b8f0,0x77ff440077ff4400,0x77cc77cc77cc77cc,0x88f088f088f088f0,0x8800f8f08800f8f0,0x77ff770077ff7700,0x88ff880088ff8800,0xbbf0bbf0bbf0bbf0,0x4f0f44004f0f4400,0xf3ffc000f3ffc000,0xcf00cf00cf00cf0,0xc00fcf00c00fcf0,0xfcf000f0fcf000f0],[0x3ff03ff03ff03ff0,0xa0a020a0a0a020a0,0xf3fff000f3fff000,0xc030c030c030c030,0x33cc330033cc3300,0x8c00cc008c00cc00,0xa8a08800a8a08800,0x5450440054504400,0xaeaaeeaaaeaaeeaa,0xa2aa22aaa2aa22aa,0x33f0330033f03300,0x8800a8a08800a8a0,0x8800080088000800,0x880088aa880088aa,0x88aa880088aa8800,0x5f5d00005f5d0000],[0x5fdf00005fdf0000,0xfcfcf030fcfcf030,0xa0cca0cca0cca0cc,0xa0a80088a0a80088,0xfccffcc0fccffcc,0x3f003f003f003f0,0xf3f000f0f3f000f0,0xf3f033f0f3f033f0,0x8888f0f08888f0f0,0x7777ff007777ff00,0x8888ff008888ff00,0xbbbbf0f0bbbbf0f0,0xbbbbff00bbbbff00,0x4444ff004444ff00,0x3300f0003300f000,0xf3f0ff00f3f0ff00],[0x3300fff03300fff0,0xcc000f00cc000f00,0xb8b8f0f0b8b8f0f0,0x88f800f088f800f0,0xb000f000b000f00,0x40f000f040f000f0,0xbbb0fff0bbb0fff0,0x44f400f044f400f0,0xf3c0ff00f3c0ff00,0xcfc00f00cfc00f0,0x4500050045000500,0xcfcccfcccfcccfcc,0xfc30f0f0fc30f0f0,0x3f30fff03f30fff0,0xccf000f0ccf000f0,0xfcc0f000fcc0f00],[0xf0ccf000f0ccf000,0x4444cc444444cc44,0xccccc0ccccccc0cc,0x8ccc00008ccc0000,0xa888a000a888a000,0x5444500054445000,0x88a800a088a800a0,0x4454005044540050,0xcccccc0ccccccc0c,0xc0cc0000c0cc,0x5f001f005f001f00,0x5ff05ff05ff05ff0,0xc000ccc0c000ccc,0xa00aa00aa00aa00a,0xc0ccc000c0ccc000,0x888ccccc888ccccc],[0x4444000444440004,0xa2002200a2002200,0x5100110051001100,0x8880880088808800,0x8088008880880088,0x4044004440440044,0x88aa08aa88aa08aa,0x8800888088008880,0x4c0c0c0c4c0c0c0c,0xb0b0b0f0b0b0b0f0,0x70f0707070f07070,0x8ccc8c8c8ccc8c8c,0x8f8f00008f8f0000,0x8800ff008800ff00,0xffb0ffb0ffb0ffb0,0xb0b00000b0b00000],[0x40f040f040f040f0,0xbb000000bb000000,0x44ff000044ff0000,0x4040f0f04040f0f0,0xbbb0bbb0bbb0bbb0,0x44f444f444f444f4,0x4f444f444f444f44,0xbbbbb0b0bbbbb0b0,0x4444f4f44444f4f4,0x4f4f44444f4f4444,0xbbbbbb00bbbbbb00,0x4444ff444444ff44,0x44ff444444ff4444,0xb3b30000b3b30000,0x5f4c5f4c5f4c5f4c,0x5f5f4c4c5f5f4c4c],[0xb3b3a0a0b3b3a0a0,0x5f505f505f505f50,0xafa0afa0afa0afa0,0x5f5f50505f5f5050,0xafafa0a0afafa0a0,0x40cc40cc40cc40cc,0xaf000000af000000,0x50ff000050ff0000,0x50dc50dc50dc50dc,0xafafaf00afafaf00,0x5050ff505050ff50,0x50ff505050ff5050,0x40c040c040c040c0,0xb030b030b030b030,0xbb330000bb330000,0x50f0000050f00000],[0xaf0f0000af0f0000,0x54fc54fc54fc54fc,0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0x55ff44cc55ff44cc,0xbb33aa00bb33aa00,0x55f055f055f055f0,0x55ff50f055ff50f0,0xaf0faa00af0faa00,0x55ff550055ff5500,0xaaffaa00aaffaa00,0x4040c0c04040c0c0,0xb0b03030b0b03030,0xbb003300bb003300,0xaf000f00af000f00,0xaeae0c0caeae0c0c],[0xbaba3030baba3030,0xbbaa3300bbaa3300,0xafaa0f00afaa0f00,0x44cc00cc44cc00cc,0x55dd00cc55dd00cc,0xffc00000ffc00000,0x3c3c3c3c3c3c3c3c,0xc0ffc0c0c0ffc0c0,0xcfc0cfc0cfc0cfc,0xa800a800a800a800,0xa8a80000a8a80000,0x5504550455045504,0xff0c0000ff0c0000,0xf3000000f30000,0xfff30000fff30000,0x5151000051510000],[0xaa20aa20aa20aa20,0x8a8a00008a8a0000,0xfcf00000fcf0,0x8a0a8a0a8a0a8a0a,0x30f0000030f00000,0xcf0f0000cf0f0000,0x4400000044000000,0xbbffaaaabbffaaaa,0xcf0fcc00cf0fcc00,0xc000cc00c000cc00,0xa080a080a080a080,0xa0a2a0a2a0a2a0a2,0xf0f30000f0f30000,0xaa880000aa880000,0xa020a020a020a020,0x88aa000088aa0000],[0x3300f3f03300f3f0,0x3333ff003333ff00,0xff0cff00ff0cff00,0x3000f0003000f0,0xaa00ee00aa00ee00,0x5050d0d05050d0d0,0x5500dd005500dd00,0xfff03330fff03330,0xf300f000f300f000,0x8800aa008800aa00,0xc000f000c000f000,0x30f000f030f000f0,0xf333f000f333f000,0x33f300f033f300f0,0xf3330000f3330000,0xaaa00000aaa00000],[0xccccc000ccccc,0xcc0ccccccc0ccccc,0x5055000050550000,0x4444040444440404,0xcc0ccc00cc0ccc00,0xa0f0f0f0a0f0f0f0,0x4444440044444400,0xc0c0c000c0c0c00,0x4444004444440044,0xfcfcf0fcfcfcf0fc,0xc0c000c0c0c000c,0xfcfffcfcfcfffcfc,0xa0aaa0a0a0aaa0a0,0x5055505050555050,0x5000505050005050,0x8080808080808080],[0x4040404040404040,0xffc0ffc0ffc0ffc0,0x3f3f00003f3f0000,0xc0f0c0f0c0f0c0f0,0xf0f0c0c0f0f0c0c0,0xf0f0c0c0f0f0c0c,0xc0c0f0f0c0c0f0f0,0xf0000000f00000,0xff0f0000ff0f0000,0xf0000000f000000,0xffff0f00ffff0f00,0x302ffaa0302ffaa,0xfcfe00aafcfe00aa,0xa8a00000a8a00000,0x5554550055545500,0xa8fca8a8a8fca8a8],[0xfeaafefefeaafefe,0x575f0000575f0000,0xabaf0000abaf0000,0xfefaaaaafefaaaaa,0x20aaaaa020aaaaa,0xeeee4444eeee4444,0xeeeeee00eeeeee00,0x22ff222222ff2222,0xfffa0000fffa0000,0xfffaff00fffaff00,0xff0aff00ff0aff00,0xcece0a0acece0a0a,0xaff0a0a0aff0a0a,0xeeccaa00eeccaa00,0x5500ffaa5500ffaa,0xfca8fca8fca8fca8],[0xfc54fc54fc54fc54,0xddcc5500ddcc5500,0x5555aaaa5555aaaa,0xfcfca8a8fcfca8a8,0xfcfc5454fcfc5454,0xff54ff54ff54ff54,0x54005400540054,0x5454000054540000,0xabab0000abab0000,0x202aaaa0202aaaa,0x1155000011550000,0xeeffaaaaeeffaaaa,0xfefefafafefefafa,0xee00aa00ee00aa00,0x1100550011005500,0x5500554455005544],[0xaaaf0000aaaf0000,0xaaa0aaaaaaa0aaaa,0xfaffaaaafaffaaaa,0x2233222222332222,0xa0f0a0a0a0f0a0a,0xdddd0000dddd0000,0xfffafffafffafffa,0x505000005050000,0xff0aff0aff0aff0a,0xa000a000a000a,0xa0a00000a0a0000,0xf5f50000f5f50000,0xf0a0f0a0f0a0f0a,0xffaa0000ffaa0000,0x55000000550000,0xf0faf0faf0faf0fa],[0xaa000000aa0000,0xff550000ff550000,0xf5f0f5f0f5f0f5f0,0xff55ff00ff55ff00,0xaaaa8888aaaa8888,0x5555444455554444,0xbbbbaaaabbbbaaaa,0x8888aaaa8888aaaa,0x5555505055555050,0xffaaaaaaffaaaaaa,0xaaaaaa00aaaaaa,0xaaaaaa00aaaaaa00,0x5555550055555500,0xaaaaffaaaaaaffaa,0xaaaa00aaaaaa00aa,0x4ccccc004ccccc],[0xffaa0000ffaa,0xffffffa0ffffffa0,0xffa00000ffa0,0x5f0000005f0000,0x5a5a5a5a5a5a5a5a,0xececa0a0ececa0a0,0xfa00f000fa00f0,0xfafa0000fafa,0xf0f0a0a0f0f0a0a0,0xf0f05050f0f05050,0xa0aaaaa0a0aaaaa,0xaaaa0a0aaaaa0a0a,0xeecc040c040c040c,0xc8d50000c8d50000,0x372a372affaaffaa,0xffccffcc37003700],[0xffff373fc8c00000,0xfbf33333c8c00000,0xcdcf050fc8c00000,0x373f373fc8c0c8c0,0xaaaa222a222a222a,0xff00370037003700,0xffcc050c050c050c,0x3200fa00ff00ff00,0x3333fbf3faf0faf0,0x88888aaaaaaaa,0x50fcdcfcccccccc,0xaa88228822882288,0x5544114411441144,0xfafa323232323232,0x77007777007700,0xffff0000000d0000],[0xfff2fff2fff2,0x2222ffffff00ff00,0xc8c0000000000000,0xc8c00000ffff0000,0xfefcfefcfefc,0xffff040c040c040c,0xffff323032303230,0xc8c00000faf0faf0,0x3230faf000000000,0xfaf00000c8c00000,0xffffcccccccc,0xc8c00000faf00000,0xc8c00000cccccccc,0xff0aff0affaaffaa,0x50f050ffaf0faf0,0xffccffccffc0ffc0],[0xcccc0000c8c00000,0xfffffaf0faf0,0xc8c00000cccc0000,0xfaf0fefcfefcfefc,0x40c040c040c,0xccccfefcfefcfefc,0x323032303230,0xc0c0c0c0c8c0c8c0,0xaa44ee44ee44ee,0xaa00ee44ee44ee44,0xffaa33aa33aa33aa,0xaaccaaccaaccaa,0xffcc3300bb883300,0xffccff88ff88,0xffffff33aa22aa22,0xffcc0000aaaaaaaa],[0xffff050405040504,0xffff0000000c0000,0xffff000c000c000c,0x33ffffff00ff00,0xffcc774477447744,0xffccbb88bb88bb88,0xc000c0faf2faf2,0x1144114455005500,0xffff000f000c000c,0x3333777744444444,0x3333ff33cc00cc00,0x333333ff00cc00cc,0x8888ff88ff88,0xaaaa666666666666,0xff0033cc33cc33cc,0xf8f00000f8f00000],[0xff88ff88aa88aa88,0xaa88aa88ff88ff88,0x33003300ff88ff88,0x880088ff88ff88,0xffff000000770000,0x88888888ff00ff00,0xff33ff3388008800,0x77ff77ff00cc00cc,0x6666666600000000,0xdddd000088880000,0x7777777700440044,0xbb88bb88ff88ff88,0xff88ff88bb88bb88,0x2222222277227722,0xee00ee00ee00,0xee00ee00ee],[0xfff2fff200000000,0xff22ff22aa22aa22,0xaa22aa22ff22ff22,0x22222222ffaaffaa,0xdddd000000dd0000,0xffffff22ff22ff22,0xdd00dd00dd00,0xffccffccbb00bb00,0xfefcfefc00000000,0xfefcfefc,0xffffffff040c040c,0xffffffff32303230,0xffff0000050f0000,0xfaf00000f0f00000,0xffccffccaa00aa00,0xeecc0000aa000000],[0xee44ee44aa00aa00,0xffccffcc00440044,0x220022ffaaffaa,0x33003300ffaaffaa,0xccaaccaa00aa00aa,0xf0e0f0e0f0a0f0a,0xccdd000000550000,0xccee000000000000,0xcceecceeccee,0xcccc000000880000,0xffccffcc00880088,0xaacceecceeccee,0xcc44cc44cc44,0xddccddccddcc,0xff55ff55ffaaffaa,0xaa00aa0055005500],[0xcc00cc00aaaaaaaa,0xffcc0000aa880000,0xff33ff33aaaaaaaa,0xffccffccbb88bb88,0xbb33bb33ff00ff00,0xaa88aa88ff00ff00,0x22222222eeaaeeaa,0xffffffff33cc33cc,0xcc33cc3300000000,0xffffffff05040504,0xfff3fff300000000,0xffcc000000cc0000,0xaa88aa88aa88,0x554455445544,0xaa66aa66aa66aa66,0xffbbffbb00880088],[0xfaf2faf2,0xcccccc00cccc,0xee22ee22aa22aa22,0xaa22aa22ee22ee22,0xffffbbaabbaabbaa,0x88aa88aa88aa,0xee22ee22aaaaaaaa,0xee00ee00aaaaaaaa,0xeeee2222aaaaaaaa,0xff22ff22aaaaaaaa,0xffccff00ff00,0xffcc3300ff00ff00,0x2222222288888888,0x33003300cc00cc00,0x33003300cc00cc,0xcc88cc88aaaaaaaa],[0xaa00aa0000aa00aa,0xaa55aa55aaaaaaaa,0xcc33cc33cccccccc,0xff00ff88ff88ff88,0xff00770077007700,0xaa00ee00ee00ee00,0xaa00ee00ee00ee,0xff00ff44ff44ff44,0xff00bb00bb00bb00,0xffaaff22ff22ff22,0x5500dd00dd00dd00,0xaaaa22aa22aa22aa,0xaa00aa88aa88aa88,0x5500554455445544,0xaaaaaaeeaaeeaaee,0xaaaaaa22aa22aa22],[0xaa88aa88aa88aa,0x77007700000000,0x7700770000000000,0x77007700,0x88ff88ff00000000,0xff00ff00880088,0xff00ff00ff88ff88,0x7777777722222222,0x88008888888888,0x44444444eeeeeeee,0xeeeeeeee44444444,0x11ff11ff00000000,0xee00ee00000000,0xff11ff1100000000,0xffeeffeeff00ff00,0xeeee000000000000],[0xff00ff00ffeeffee,0xee00eeeeeeeeee,0xeeeeeeeeee00ee00,0xeeeeeeee00ee00ee,0xee00ee00eeeeeeee,0xfffffffff2f2f2f2,0xd0d0d0d00000000,0xdd00dd00000000,0x22ff22ff00000000,0xff00ff00220022,0xff22ff2222222222,0x22ff22ff22222222,0xbbffbbff00000000,0xff44ff4400000000,0xbb00bb00000000,0xff00ff00440044],[0xff00ff00ff44ff44,0xffbbffbbff00ff00,0xbbbbbbbbbb00bb00,0x44444444ff44ff44,0xbb33bb3300000000,0x44cc44cccccccccc,0xcccccccc44cc44cc,0xf0f0f0f0faf0faf0,0xaaffaaffaa00aa00,0x55005500ffaaffaa,0xffaaffaa55005500,0x3377337700000000,0xffeeffeeffaaffaa,0xffaaffaacc88cc88,0xffaaffaa33223322,0xffaaffaa00aa00aa],[0x440044cccccccc,0xf0f0f0f0f0a0f0a,0xcceeccee,0x33bb33bb00000000,0xcc44cc44cccccccc,0xcccccccccc44cc44,0xaa00aacceeccee,0xddccddcc00000000,0x88cc88cc00000000,0xffffffff88cc88cc,0x88cc88cccccccccc,0xcccccccc44004400,0xcccccccc88cc88cc,0x44004400cccccccc,0x1100110055005500,0xaaffaaff88cc88cc],[0x55005500ddccddcc,0xff44ff44ffccffcc,0x44004400cc00cc,0xcc88cc88cc00cc00,0x88cc88cc00cc00cc,0xeeaaeeaacc00cc00,0x55445544ffccffcc,0xaaeeaaee00cc00cc,0xbbaabbaa33003300,0x55555555cccccccc,0xaaaaaaaacccccccc,0x55555555ff00ff00,0xffffffffaaeeaaee,0x3333ffff2222aaaa,0xff00ffaaaaaaaa,0xcc00cc00cc44cc44],[0xcc00cc00440044,0xcccc000044440000,0xcc00cc00cc88cc88,0xcc00cc88cc88cc,0xcccc0000eeeeaaaa,0xd0d0d0d0c0c0c0c,0xff88ff88ffccffcc,0xcc44cc44cc00cc00,0xaa88aa88ffccffcc,0x5511551100000000,0x7755775533003300,0xeeaaeeaa,0xdd55dd5500000000,0x33ff33ff33003300,0xaabbaabb00000000,0xf0c0f0c00000000],[0xf0c0f0c,0xffeeffeeaaaaaaaa,0xffffffff00880088,0xaaeeaaee00000000,0xffffffff00440044,0xbbaabbaa00000000,0x7755775500000000,0xeeffeeffaaaaaaaa,0x3333ffff3300ff00,0xcccc0000ffccff00,0xeeee0000aaaa0000,0xdddd000055550000,0xeeaaeeaaaaaaaaaa,0x5544554455005500,0xaaeeaaeeaaaaaaaa,0xffaaffaaff88ff88],[0xa0a0a0a08080808,0x505050504040404,0xff00ffcccccccc,0xff00ff00cccccccc,0xffaaffaaff22ff22,0xcc44cc4444444444,0xf0c0f0c0c0c0c0c,0x4444444444cc44cc,0x8888888888cc88cc,0xcccc0000cc000000,0x44444444cc44cc44,0xeeeeeeeeaaeeaaee,0x88cc88cc88888888,0x44cc44cc44444444,0xaabbaabbaaaaaaaa,0xaa88aa88aaaaaaaa],[0xf0f3f0f3f0f0f0f0,0x88888888,0x44444444,0xaa00aa00,0xffffffffffaaffaa,0xaa00aa,0x55005500,0xeeeeeeeecccccccc,0xcc00cc00]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x1818181818181818
def s0_R:List Nat:=[0,1,2]
def s0_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[3,4],[0,1,2,5,6,7])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[8,16]
def s0_QM:List Nat:=[1,2,4,32,64,0x80]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 63 2 6 64 65 0xfff s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s0s:=Packed.states g_in3 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 15 [0x35e60891a8e5971cb2a39f3477618f248e2351bc6e01a6763436c5a368b7cb161e22c3a4f14]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
def s0_x_2:=toC256 s0_d_2
set_option maxHeartbeats 0 in
theorem s0_n_2:15=s0_d_2.length:=rfl
def s0_d_3:=s0s 12 [0x35e3cc0fc43f80fec3c63c78ed8f283dd0f0ff1e1d23cf0f]
set_option maxHeartbeats 0 in
theorem s0_l_3:LevelN true s0_T 3 s0_d_3:=levelStep_fast (nl:=15) (nx:=s0_x_2) (s0h 12 3 [0x340d00d]) s0_cfg s0_l_2 s0_n_2 rfl (by decide+kernel)
def s0_x_3:=toC256 s0_d_3
set_option maxHeartbeats 0 in
theorem s0_n_3:12=s0_d_3.length:=rfl
def s0_d_4:=s0s 1 [7]
set_option maxHeartbeats 0 in
theorem s0_l_4:LevelN true s0_T 4 s0_d_4:=levelStep_fast (nl:=12) (nx:=s0_x_3) (s0h 6 3 [0]) s0_cfg s0_l_3 s0_n_3 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 5 := lowSearch s0_B s0_l_4 (by decide +kernel)

def s1_T:Nat:=0x6666666666666666
def s1_R:List Nat:=[0,1]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
def s1_Z:List SliceD:=[]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=fun _ h=>by cases h
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2],[0,3])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide)) (by decide+kernel)
def s1_PM:List Nat:=[2,4]
def s1_QM:List Nat:=[1,8]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 0 0 3 2 2 4 5 15 s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in2 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_2:=s1s 1 [3]
set_option maxHeartbeats 0 in
theorem s1_l_2:LevelN true s1_T 2 s1_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 3 [0]) s1_cfg (LevelN_nil true s1_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 3 := lowSearch s1_B s1_l_2 (by decide +kernel)

def s2_T:Nat:=0x9a9a9a9a9a9a9a9a
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s2_B s1_B s1_L (by decide+kernel)
def s2_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[1,3,4,7],[0,2,5,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[2,8,16,0x80]
def s2_QM:List Nat:=[1,4,32,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x8e8e8e8e8e8e8e8e
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
def s3_Z:List SliceD:=[]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=fun _ h=>by cases h
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,2,3,7],[0,4,5,6])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide)) (by decide+kernel)
def s3_PM:List Nat:=[2,4,8,0x80]
def s3_QM:List Nat:=[1,16,32,64]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 0x1111 0xffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 3 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x6e6e6e6e6e6e6e6e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s4_B s1_B s1_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32,64]
def s4_QM:List Nat:=[1,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 7 5 3 8 0x1249 0x7fff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 4 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x2c2c2c2c2c2c2c2c
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s5_B s1_B s1_L (by decide+kernel)
def s5_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32]
def s5_QM:List Nat:=[1,2,16,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 31 3 5 32 0x421 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 4 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x9ab29ab29ab29ab2
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x3300330033003300,3,[0,2],false):=mkSlice (w:=8) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,5,[2,3,1],true):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xff00ff00ff00ff,4,[0,2,1],false):=mkSlice (w:=0) s6_B s3_B s3_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x3300330033003300,3,[0,2],false),(0xaaaaaaaaaaaaaaaa,5,[2,3,1],true),(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true),(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xff00ff00ff00ff,4,[0,2,1],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(1,[(2,0,2)]),(3,[]),(4,[]),(5,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[1,4,5,7,9,11,12,15],[0,2,3,6,8,10,13,14])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,16,32,0x80,0x200,0x800,0x1000,0x8000]
def s6_QM:List Nat:=[1,4,8,64,0x100,0x400,0x2000,0x4000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 7 7 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (2,3)) else (1,2)) else (0,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [0x1af1f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 7 10 [0x95b]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
def s6_x_5:=toC256 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:1=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=1) (nx:=s6_x_5) (s6h 8 10 [0x3e74]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0x9898989898989898
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s7_B s1_B s1_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[8,16,0x80]
def s7_QM:List Nat:=[1,2,4,32,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 31 3 5 32 0x421 0x7fff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 4 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x1a1a1a1a1a1a1a1a
def s8_R:List Nat:=[0,1,2]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s8_B s1_B s1_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s8_s_0
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,3,4],[0,2,5,6,7])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,16]
def s8_QM:List Nat:=[1,4,32,64,0x80]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 1 1 31 3 5 32 0x421 0x7fff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in3 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_3:=s8s 1 [7]
set_option maxHeartbeats 0 in
theorem s8_l_3:LevelN true s8_T 3 s8_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 4 [0]) s8_cfg (LevelN_nil true s8_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 4 := lowSearch s8_B s8_l_3 (by decide +kernel)

def s9_T:Nat:=0xacacacacacacacac
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
def s9_Z:List SliceD:=[]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=fun _ h=>by cases h
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide)) (by decide+kernel)
def s9_PM:List Nat:=[4,8,32,0x80]
def s9_QM:List Nat:=[1,2,16,64]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 0 0 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_2:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_2:LevelN true s9_T 2 s9_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 3 [0]) s9_cfg (LevelN_nil true s9_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 3 := lowSearch s9_B s9_l_2 (by decide +kernel)

def s10_T:Nat:=0x1ab21ab21ab21ab2
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,3,11)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s10_B s1_B s1_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff,4,[0,2,1],false):=mkSlice (w:=0) s10_B s3_B s3_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s10_B s8_B s8_L (by decide+kernel)
theorem s10_s_3:SliceProp true s10_R s10_T (0xaaaaaaaaaaaaaaaa,4,[2,3,1],true):=mkSlice (w:=1) s10_B s7_B s7_L (by decide+kernel)
theorem s10_s_4:SliceProp true s10_R s10_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_5:SliceProp true s10_R s10_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s10_B s4_B s4_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xff00ff00ff00ff,4,[0,2,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,3,1],true),(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true),(0x3333333333333333,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
 · exact s10_s_3
 · exact s10_s_4
 · exact s10_s_5
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,4,5,7,9,11,12],[0,2,3,6,8,10,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,16,32,0x80,0x200,0x800,0x1000]
def s10_QM:List Nat:=[1,4,8,64,0x100,0x400,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 6 6 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (65541,5)) else (65538,4)) else (bif bt v 3 then (8,4) else (7,4))) else (bif bt v 2 then (65537,3) else (1,3))) else (bif bt v 1 then (2,2) else (0,2)))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_4:=s10s 1 [0xa602d]
set_option maxHeartbeats 0 in
theorem s10_l_4:LevelN true s10_T 4 s10_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 9 [0]) s10_cfg (LevelN_nil true s10_T 3) rfl rfl (by decide+kernel)
def s10_x_4:=toC256 s10_d_4
set_option maxHeartbeats 0 in
theorem s10_n_4:1=s10_d_4.length:=rfl
def s10_d_5:=s10s 4 [0x705cb0b8c78f941f]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=1) (nx:=s10_x_4) (s10h 22 9 [0x117234061911f1743]) s10_cfg s10_l_4 s10_n_4 rfl (by decide+kernel)
def s10_x_5:=toC256 s10_d_5
set_option maxHeartbeats 0 in
theorem s10_n_5:4=s10_d_5.length:=rfl
def s10_d_6:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_6:LevelN true s10_T 6 s10_d_6:=levelStep_fast (nl:=4) (nx:=s10_x_5) (s10h 13 9 [0x289cb2929f]) s10_cfg s10_l_5 s10_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 7 := lowSearch s10_B s10_l_6 (by decide +kernel)

def s11_T:Nat:=0x83cc83cc83cc83cc
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,14,15),(1,0,2),(2,8,12),(3,0,8)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s11_B s4_B s4_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s11_B s1_B s1_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s11_B s8_B s8_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true),(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,6,7,8,9,15],[0,1,4,5,10,11,12,13,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x8000]
def s11_QM:List Nat:=[1,2,16,32,0x400,0x800,0x1000,0x2000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 3 3 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65539,2) else (0,2)) else (1,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_5:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s11h 5 6 [0x69]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T:Nat:=0xbcbcbcbcbcbcbcbc
def s12_R:List Nat:=[0,1,2]
def s12_E:List (Nat×Nat×Nat):=[(0,6,7),(1,0,2),(2,0,4)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s12_B s1_B s1_L (by decide+kernel)
def s12_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s12_s_0
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,4,5,7],[0,1,6])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,16,32,0x80]
def s12_QM:List Nat:=[1,2,64]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 1 1 7 5 3 8 0x1249 0x7fff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in3 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [7]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 4 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x83cccf0c83cccf0c
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,30,31),(1,0,2),(2,2,6),(3,0,8),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xaa000000aa000000,3,[1,2],true):=mkSlice (w:=25) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0x8888888888888888,5,[3,4,2],true):=mkSlice (w:=3) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xaaaa0000aaaa,4,[1,3,2],false):=mkSlice (w:=1) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0x555500005555,4,[1,3,2],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xaa00aa00aa00aa00,4,[4,2,1],true):=mkSlice (w:=9) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,4,[1,3,4],false):=mkSlice (w:=0) s13_B s4_B s4_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0x5500550055005500,3,[4,2,1],true):=mkSlice (w:=8) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_15:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false):=mkSlice (w:=1) s13_B s6_B s6_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x4040404040404040,3,[3,4],false),(0xa0a00000a0a0000,3,[1,3],false),(0xff000000ff000000,4,[1,2,0],true),(0xaa000000aa000000,3,[1,2],true),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0x8888888888888888,5,[3,4,2],true),(0xaaaa0000aaaa,4,[1,3,2],false),(0x505000005050000,3,[1,3],false),(0x555500005555,4,[1,3,2],false),(0xaa00aa00aa00aa00,4,[4,2,1],true),(0xf0f0f0f0f0f0f0f,4,[1,3,4],false),(0x5555000055550000,4,[1,2,3],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5500550055005500,3,[4,2,1],true),(0x5555555555555555,7,[1,2,3,4],false),(0xaaaaaaaaaaaaaaaa,7,[1,2,3,4],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s13_s_0
 · exact s13_s_1
 · exact s13_s_2
 · exact s13_s_3
 · exact s13_s_4
 · exact s13_s_5
 · exact s13_s_6
 · exact s13_s_7
 · exact s13_s_8
 · exact s13_s_9
 · exact s13_s_10
 · exact s13_s_11
 · exact s13_s_12
 · exact s13_s_13
 · exact s13_s_14
 · exact s13_s_15
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(5,[(0,0,2)]),(5,[(2,0,1)]),(5,[(2,0,2)]),(5,[(1,0,1)]),(13,[]),(14,[]),(5,[(3,0,1)]),(5,[(0,0,1)]),(5,[(3,0,2)]),(14,[(0,0,3)]),(14,[(0,0,2)]),(5,[(3,1,2)]),(5,[(1,0,2)]),(15,[(3,1,2)]),(14,[(2,0,3)]),(14,[(2,0,2)]),(5,[(0,1,2)]),(15,[]),(5,[(3,0,1),(3,3,2)]),(14,[(0,0,2),(3,4,1)]),(5,[(0,1,2),(3,3,0)]),(5,[(0,0,1),(1,0,1)]),(5,[(2,0,1),(3,3,2)]),(5,[(2,1,2)]),(5,[(0,0,2),(1,3,1)]),(5,[(0,0,2),(3,3,1)]),(5,[(0,1,2),(1,3,0)]),(5,[(1,0,2),(0,3,1)]),(5,[(3,0,1),(1,3,2)]),(5,[(2,0,2),(3,0,2)])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[2,3,8,9,10,11,14,15,18,19,22,23,24,25,31],[0,1,4,5,6,7,12,13,16,17,20,21,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[4,8,0x100,0x200,0x400,0x800,0x4000,0x8000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000,0x80000000]
def s13_QM:List Nat:=[1,2,16,32,64,0x80,0x1000,0x2000,0x10000,0x20000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 43 43 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (1697,12) else (1564,12)) else (bif bt v 11 then (1376,12) else (1330,12))) else (bif bt v 10 then (bif bt v 11 then (1293,12) else (1292,12)) else (bif bt v 11 then (905,12) else (901,12)))) else (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (665,12) else (478,12)) else (bif bt v 11 then (220,12) else (216,12))) else (bif bt v 10 then (bif bt v 11 then (133,12) else (118,12)) else (bif bt v 11 then (117,12) else (107,12))))) else (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (105,12) else (96,12)) else (bif bt v 11 then (90,12) else (88,12))) else (bif bt v 10 then (bif bt v 11 then (78,12) else (73,12)) else (bif bt v 11 then (55,12) else (13,12)))) else (bif bt v 9 then (bif bt v 10 then (1185,11) else (119,11)) else (bif bt v 10 then (116,11) else (86,11))))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (83,11) else (38,11)) else (bif bt v 10 then (37,11) else (36,11))) else (bif bt v 9 then (1190,10) else (35,10))) else (bif bt v 8 then (bif bt v 9 then (34,10) else (33,10)) else (bif bt v 9 then (32,10) else (30,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (28,10) else (27,10)) else (31,9)) else (bif bt v 8 then (29,9) else (26,9))) else (bif bt v 7 then (bif bt v 8 then (25,9) else (24,9)) else (bif bt v 8 then (23,9) else (22,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (19,9) else (3,9)) else (20,8)) else (bif bt v 7 then (18,8) else (17,8))) else (bif bt v 6 then (bif bt v 7 then (16,8) else (15,8)) else (bif bt v 7 then (12,8) else (7,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (21,7) else (14,7)) else (bif bt v 6 then (5,7) else (4,7))) else (bif bt v 5 then (65540,6) else (65538,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (11,6) else (10,6)) else (bif bt v 5 then (8,6) else (6,6))) else (bif bt v 4 then (65544,5) else (65543,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (65541,5)) else (bif bt v 4 then (65539,5) else (9,5))) else (bif bt v 3 then (65537,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def s13s:=Packed.states g_in5 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_2:=s13s 9 [0x1f4c3d4c01eafa24200f9e1ea606c11e1e6600812f514601435446e602a1143210798a54604731442]
set_option maxHeartbeats 0 in
theorem s13_l_2:LevelN true s13_T 2 s13_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s13h 2 46 [84]) s13_cfg (LevelN_nil true s13_T 1) rfl rfl (by decide+kernel)
def s13_x_2:=toC256 s13_d_2
set_option maxHeartbeats 0 in
theorem s13_n_2:9=s13_d_2.length:=rfl
abbrev s13L3:=LevelN true s13_T 3
theorem s13g3 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 2 43 43 9 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16 s13_t.perms s13_x_2 Wp hs=true):s13L3 Wp:=levelStep_fast (nl:=9) (nx:=s13_x_2) hs s13_cfg s13_l_2 s13_n_2 rfl h
def s13d3_0:=s13s 56 [0x20de1a00041907880882624d66433d0180d021628646b429518802399291cc74c84c4b08eaa8940370679803ac006798833c52a316e0830cf38000830cfa880,0x10311e190296c2a3266c205466459b177e131262cc8b828c4c499104c6819160989531098dc341059b237e13120645992046477131260418a54620831480c80,0xd51880022f932007d92500145786859d78582a1d44a7d7173ea8e8bdf512b3153931b1529183d452a31000f354683c514a8c478a288c67e288c001136990cf4,0xb98a1aa310b98a19185fd508310a1aa106214514a8c4085fd5188a8436494085]
set_option maxHeartbeats 0 in
theorem s13l3_0:s13L3 s13d3_0:=s13g3 (s13h 9 46 [0xd906c80d90]) (by decide+kernel)
def s13d3_1:=s13s 39 [0x48c40370af92400758af92310408af8a32000812f53417a8a24620811251464479544a004121e6680441228c45052a237402cf8a54620d95446e680a71435462,0x161e628e05ee3824a582624de646c203e0c4fb63a0ed14a8c4d823c3b4c4003cc5191b000f332047800f3340798a2a047879961b0808b099020520a54803c714,0x22c3cc5201b0008b0f340000f30f547b40007df0f531005a10f5303610108b3100dc1ea600eb001ea6200fba1ea626c11e1ea62001e61eb51001]
set_option maxHeartbeats 0 in
theorem s13l3_1:s13L3 s13d3_1:=s13g3 (s13h 25 49 [0x769b41a0d16a986a16c3416c8b651a0d468366b20d9]) (by decide+kernel)
def s13_d_3:=(s13d3_0++s13d3_1)
theorem s13_l_3:s13L3 s13_d_3:=(LA s13l3_0 s13l3_1)
def s13_x_3:=toC256 s13_d_3
set_option maxHeartbeats 0 in
theorem s13_n_3:95=s13_d_3.length:=by decide+kernel
abbrev s13L4:=LevelN true s13_T 4
theorem s13g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 3 43 43 95 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16 s13_t.perms s13_x_3 Wp hs=true):s13L4 Wp:=levelStep_fast (nl:=95) (nx:=s13_x_3) hs s13_cfg s13_l_3 s13_n_3 rfl h
def s13d4_0:=s13s 56 [0x19f50c40033c5199b000cf33000cf546a0cf14560419ef0e410619f50e40020c33cd80820c33ce819f6aa1cb6663c6c2713c4e7e114b2d1e20b272c3c30274,0xf0c820ed1e020ed203600083b46c5a7b456143b4565a5b4560b9083c07801b836cd01d60036cd4011d49c01f8c9c1b62951a91d47cb4660b41b62065adc19e52,0x4fce3e5ab1f3f28fad582b068da2b151a02700b428ccd805a3300b4a8d402d20365a14566d68ad6951691f6d1716a4bec9c26368b8c8d04b4c8becb417210768,0x10a195a20a193bf600d9364e2a92d4444552669d68b]
set_option maxHeartbeats 0 in
theorem s13l4_0:s13L4 s13d4_0:=s13g4 (s13h 52 46 [0xa5a850b2fe592cd4b20349af05a21341a1b6441b50da2364241a22c94105b3af]) (by decide+kernel)
def s13d4_1:=s13s 56 [0x50034527003432706480c06c000b00a4236000b0210002c0a911f80603600c0f0d0001607888c0f041e3f06c93842c3649c1c61b24e143b84e143404e1431056,0x78900441fb4e85fe083dce8fd63e5ab20567e91f322130e51191039321512d320f72d1a2a627155fec0782ab3432d602fd2722fd80d830780b8792809d8052a3,0x1bc3c3204106780410680d80010419b020de1681041907890640820c82401041904084000820c821020c83c393f8902b440f726b33098935971fbc8158bfc110,0x262809c0020c5199b000833300083546a0010680d810628ac106a8b41074261d0104]
set_option maxHeartbeats 0 in
theorem s13l4_1:s13L4 s13d4_1:=s13g4 (s13h 32 56 [0x5068b4b2506859283641b203492ab425fc0726a0349]) (by decide+kernel)
def s13d4_2:=s13s 56 [0xd5104c49c263709c26340b8084c4b826260b9884c4b9f8807b9996b48119fd481591dc3dc9d104c481981098903a15689893880a5949fcc7c10760ac1061325c,0x872d82a24e7fb1f2c1512b3fc8f8a8e613b60a890330a891c939fdc81588151cc3323e8220742ad2028cdf83dc9cb5a2e0a30f727440f7a066581ee56c41ef70,0x4e4226c881ca70220722732056d80881d0110e8740008808420020f0d441e08390220f0424190220212019642e1cb119f968674814832c854390ce902d103cba,0x83c310220f1020800220f1044021de1c9c107872644048]
set_option maxHeartbeats 0 in
theorem s13l4_2:s13L4 s13d4_2:=s13g4 (s13h 65 63 [0x12e8483643da0355fe55fc06c3425da082d26922d04269b446ab649b21b66521d90b29bc5a4d916821366ad24]) (by decide+kernel)
def s13d4_3:=s13s 56 [0x82a10720a30440e808cfcac402d4ac1de40ac088e501981136a0330226d2b000441520bf0020660008820420220a8e42ea0881c8111c95844dc1033022041a72,0x6a0078aa8d44052a33003c527362068e6620a8d1cd4b5e405198019f938011c938013693880ab8662029019a21014668840d1ccc47640ac0082a1082d8008198,0x22a52b3ff952938aaff103922fc40cc4070cacffa3e0dd2056183205626d2392700dc40c81d600819806e206c0c50040ccd880a331014a8c44052a35000f554,0x19883c9cd883c9c0083c41b000220f36152a627002a527152882b]
set_option maxHeartbeats 0 in
theorem s13l4_3:s13L4 s13d4_3:=s13g4 (s13h 47 78 [0x34b3928b38323852bd97f45f7e4d2cca4941b3df60d2d175ffb923d41cd7fd7f9c90]) (by decide+kernel)
def s13d4_4:=s13s 56 [0x44d96a3523f843939923f96844cbec9c5f6f0b5a840c9cb3526330cfea27065eab86a10bc5a8d598abc9cc8abcb454e989c00a9c9c54f40b808a9cb854e6924e,0x6ad4a841aa702d46a273d44ed45624e10b05a8cc1460b51b0847513834416a33077ea2707182d4666c0b519816a546ad410ef0d4cb526354465a8d4cb50439a8,0x569e203500b4f0d54ad3c3c07cda7872b4f041e0d044849c682f0b410769e1e0105c8419e1611e958bdca16a00c7d9a0049c557fb51a8acf513860f513a76aa0,0x8514d828af0b568454b809674b82eb68b568834b]
set_option maxHeartbeats 0 in
theorem s13l4_4:s13L4 s13d4_4:=s13g4 (s13h 47 73 [0x5bc02de1b7fd6dbf9bf87f281428587f459c450a82802ce0fe6fe02be37f015f007f0fe00ab95fc01574d4]) (by decide+kernel)
def s13d4_5:=s13s 56 [0xab66788051152e240843938a10593810bf958006cbc3519e80286a2822af0f0906f0b4c88f4b4c8ad4b4c8d2cb4c920cb478650b4c9204b4c96c4b400a3c1088,0x940660e3043e266cc3e24e045f25600085fccc00118099811414a90454200a1a9b020d933020d9546a000850ccc1c6001144200043e26c04602562a1285a2822,0x115b99800bf8833003011066282950841360d910660d95420d40050c41985fc4158516c15800a28a33360028a660028aa8d428a28ac28aa8b50123e8071f022f,0x286a894286a89cd850c9c00be49c2ff709c2fe809d105fc9d38adcb511]
set_option maxHeartbeats 0 in
theorem s13l4_5:s13L4 s13d4_5:=s13g4 (s13h 53 91 [0x8d869499959a506c8b4a0d2920d2c94a06d0da3bfcbfc834a85a1498486d11279a8ba3ed9]) (by decide+kernel)
def s13d4_6:=s13s 56 [0x7440539414a9042e65052a410059f546a08b14a8d414e0022cd42fea89c03706c9b004069383143649cda02c9c14e1b2a8d42e61b2a8d41461b2a8d42e61b24e,0x39988fc513916223f3506591f96911e693811e697084c51380022133600041622909b331436662b527138942700dc3626c6c2fe4e17f544a17f14a8d400a2a23,0xb0b52e07784d970104dbc2490147041366c5b51f06295c93a04451388245128010487a9a801049e69a88245138115c8a3300044126a80f144e0424e28cc89609,0x11e47c20214a5a6490e5a6490a5a8131f04dd80b53a1a6d82b06984d973704d92380209bb07409]
set_option maxHeartbeats 0 in
theorem s13l4_6:s13L4 s13d4_6:=s13g4 (s13h 55 100 [0x2a1bf0ac6ca58b4a290a0d91296a08566bbf942fbf93467df8364befc6a1668a05909]) (by decide+kernel)
def s13d4_7:=s13s 56 [0x7a923517a8a27040a414746492c1c9210a96800408929b049451233225824a661290014a6a0c50014a6a008f24e0a514a8d414e00294d420200294d425214a5a,0x48840010291522120a54490400f1c91a8f1c5138d00489350008115f36005b5270015f2551040370af9b03ac57c9c2be29a4e00b6e4e15f1448cdf057c519801,0x8aed234e41966065a009164c0008684d80010c88a42002bb251a7d82b06e8bb9585dc2d4ac42f02a4e01b92124007580484904b6e29a4e00102905211b00081,0x7990c970904864acb76432560f31632e2478b19396e458cb84821da56129002c26c002c229a6c101002c26c6c11e2c26c0008aecd4]
set_option maxHeartbeats 0 in
theorem s13l4_7:s13L4 s13d4_7:=s13g4 (s13h 46 108 [0x11fe123383384d036c7f46c7f16cf60d92686da80d16cc9b22d9834068320d3b9]) (by decide+kernel)
def s13d4_8:=s13s 56 [0x5c0f3305c001e61da6c041e61da74641da5a01e03ccd811e00d4cd4c8d4cb409244b89226924e8191f120a62b222412b120ade938d449049d02e2c64e644325a,0x5a14705e0d4432f0b4c96fcb4003b45199b000ed33000ed546a08f001da6a0ed145608f0ed2d40d8769581076bc3932041da72581da56001e64c001e65c041e6,0x486c9cb0f3cac22e79e56001022ca6c00b824c81d1f09480f06a0c5f04a0c501e0d5e052a3505380f06a10101e0d4d823fc1a84a7c168407c168178b0720eff0,0x192e2bd352e2152d325c7a26a147243270249324724930e52d2e190d938c1]
set_option maxHeartbeats 0 in
theorem s13l4_8:s13L4 s13d4_8:=s13g4 (s13h 39 118 [0x168215ba1341a124d06c8349a2d369654f4b24d4fe27fd49a6ecce704]) (by decide+kernel)
def s13d4_9:=s13s 56 [0x25cb3295f881938674b04b4b1724acb0afd319962e395961e995845cf4cad0462f82117f014a8420429c070108100102b95221b080ae330081f27025c52472,0x7a00c1a5604a89e9c912c3d53a225938c70522f44b9a4758e1518d600cc655800604ca8962a31ac8272b225892a665904a56584de7a666584de98cc896137998,0x443a66d808874d8088745198113ad83913a85a968113af43c13788193917e24610233a3824a3d770470048a60d288f5c8e00124b99429c00230810a30428ca6,0xa3820b935020b9e878649365a649325a0505a5605056560c904426660e3000825d0812e4164e0c9]
set_option maxHeartbeats 0 in
theorem s13l4_9:s13L4 s13d4_9:=s13g4 (s13h 13 117 [0x153de5aa01ff0c7ad80fda4]) (by decide+kernel)
def s13d4_10:=s13s 56 [0x27b27804ba3d0d80927fa1d013c30738800417e2108c83eec1c83ec854b4082e5274e4082e420c33d20082e573cd4082e6c1c82e42d4b41de1725a0410217278,0x28c67be4164e710764e1137017e663dd2152d348392d1a8372d10b8214651470506a663c3684b14717525c1990a96a0c4760974fa1b0f6c854b415305e5a6415,0xe840e300082b50800105fa04202242a6714a120b2706487791c5d414209c85d4d3cb4bae08abb0105f9d1c2ea91c141f91c28c1382481046aa4783d20b274e04,0xa3047c2741f53e12b077c23968125295a1147d0863e0ef1772b0689a795810e0f436064a5191c7cc10a31800434217]
set_option maxHeartbeats 0 in
theorem s13l4_10:s13L4 s13d4_10:=s13g4 (s13h 13 46 [0x50a2ac2d6954]) (by decide+kernel)
def s13d4_11:=s13s 56 [0x98554005f99842c005f99804269380425938324005f99838c005f99a70e0d0354e4a7a0789d0925a357d84d5d9b05623b1772b17b9f196a7021c1354e0494e78,0xce00102695dd1d90f98496802548a3284780277348808c295976c22cb41161ea28e40022c3ccf00020422cf02521165a10108b2d07a8a2b04787a96842c2b451,0xd4d4003cc3d4d80022c3ccd811e00f9cd42e615a28cc03705f9b029c005f9985cc005f9980427938005fa459b0015d85f9a801ac8ee9a4f94005a99401227734,0x948008b3500dc116680eb001166a08b14d250008b14d3506284592831400459a840400459a9b0478459a8007ad431000f514666c003d4cc11e003]
set_option maxHeartbeats 0 in
theorem s13l4_11:s13L4 s13d4_11:=s13g4 (s13h 70 128 [0x2d10cff04bfd01a126d11b363b33dfcb440da696469b35e338224083494ffa829fc429fe20a2850a0d2e514]) (by decide+kernel)
def s13d4_12:=s13s 56 [0x9804298c29b03146149c0176c22cd40022e144d40022c3d45209b0008b0f5410008b0f3340008b0f30f544000f547b31005a108b342558008b14820010211668,0x14e02164d829511b994018591b9b05ccc2c519800409adaa441a010ae6a010aa7d26c001021aaa91000fa551a9b08086a99800408c29b029c00c299840400c29,0x600204d2012b4facd40373824816ce178ccbf8d548ed9c04099400409069a420452a349848a546a21f279546a70102a8d214e01784d414e0216cd80177c8dcd8,0xf6c4af2690b84592a17c52c943822964a129010ba6c01b82e4d01d600c24d400fb452cd26801f69a431402569a8314d249c009dcb0cd2017749643e00c24d43e,0x374d74b83066ba5c8611]
set_option maxHeartbeats 0 in
theorem s13l4_12:s13L4 s13d4_12:=s13g4 (s13h 54 136 [0x12d74433fc10d688ffeffb1ecbaebf7fab6ad8ff13df83452d16966e3a4ba034916dcee7fc92214]) (by decide+kernel)
def s13d4_13:=s13s 24 [0xdd8692b4338f43757acb81babd25c0d349527069c3297034c9bc9d0c6370d35e72b069af295834cfbcac1ba9625c34d1770993a0c18bb95834c5dcac69a1325c,0x4368ed7b4774b44e26be4ed998d7cd9b331629b09c4b149c4e30d64e441467c2660]
set_option maxHeartbeats 0 in
theorem s13l4_13:s13L4 s13d4_13:=s13g4 (s13h 8 46 [0x1146859c]) (by decide+kernel)
def s13_d_4:=(((s13d4_0++(s13d4_1++s13d4_2))++((s13d4_3++s13d4_4)++(s13d4_5++s13d4_6)))++((s13d4_7++(s13d4_8++s13d4_9))++((s13d4_10++s13d4_11)++(s13d4_12++s13d4_13))))
theorem s13_l_4:s13L4 s13_d_4:=(LA (LA (LA s13l4_0 (LA s13l4_1 s13l4_2)) (LA (LA s13l4_3 s13l4_4) (LA s13l4_5 s13l4_6))) (LA (LA s13l4_7 (LA s13l4_8 s13l4_9)) (LA (LA s13l4_10 s13l4_11) (LA s13l4_12 s13l4_13))))
def s13_x_4:=toC256 s13_d_4
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13_n_4:752=s13_d_4.length:=by decide+kernel
abbrev s13L5:=LevelN true s13_T 5
theorem s13g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 4 43 43 752 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16 s13_t.perms s13_x_4 Wp hs=true):s13L5 Wp:=levelStep_fast (nl:=752) (nx:=s13_x_4) hs s13_cfg s13_l_4 s13_n_4 rfl h
def s13d5_0:=s13s 56 [0x68254334b511106699a1c47c19a4425627b0cd2b4378f8336c158336c178344334ac19a4aa1c833461c9c23219a4e4b5984e4b5245e5ef245a4b34c5e449665e,0x42278bc08f583b068823c763c16a5e0ef3c5e3c10e2426e1750478f5b011e3e089b83c6e047ba1f0f081978f181813e2c3c98ec8961e3b2f8922d4398fa70669,0x8f0a371e14a8dc14e00f1b85cc01e370aa803c6e10b0078dc7855c37443c28dc7ac083b1e099107c23b3c5e9c08f1e855411e3b085823c760a30478f83ea78bc,0x30678bc1a678bc7852cb40371e36075803c6e0c50078dcd]
set_option maxHeartbeats 0 in
theorem s13l5_0:s13L5 s13d5_0:=s13g5 (s13h 128 46 [0x821bf1173f1aeb49df037e55686fea25680d77e25f36ff3c73f018f8344911c55f1e67fdd411376ffb1df1a82020d81bf9c8f0dbd88e08080b682f0a2d8a8e14,0x4cd108329b4fa8e17b2eb29597594acdf]) (by decide+kernel)
def s13d5_1:=s13s 56 [0x3cac0833cbc19e60b5c033cb50f219e5e0cf8772f04186797833ed17973c5d98f4c376c3c98dc78bf49c8bf1e371599e2f220a33c6e3c3865e0dd3c5e875b05e,0x36c51b9b000db37000db546a001b770d41b628bd0f63e041b6f0f41b66131e9106d983d025f32f24e8d92747c19f50a419e809c0033c9c0033cbc19e20ac083,0x416a5e0ef745e04eba1f1d08197963a4c7644b1d1d802fa93800a48a37021490873b02702927687d1d660db2f2d18f828c36cb5b836cb41b630e4a001b750d40,0x3a14a8dc14e01d1b97dc517813ab0767]
set_option maxHeartbeats 0 in
theorem s13l5_1:s13L5 s13d5_1:=s13g5 (s13h 191 49 [0x97f2fc11988a1ad144705a3b4a6c98e4973304af368545a263d0511c12c1951f5e4d8f155b7a01c101c48a0585266abdbe6bdbe701a2d6e41a2912edf8209bf0,0x11a2838ed0417d4110a2152ed056685aec47041a10d1125a5a24913e1361a4a091da59a8ed042d542d42d542830d0901]) (by decide+kernel)
def s13d5_2:=s13s 56 [0xe0b9b45a0b9b45e6568b410768b810768bd692dcbc1b368bc17382d1e820f05a3e5a3612f06eba2f43fd82f069ba2f00dce8d81d601d1b831403a37005f7146e,0x4bcb7a2e0d93612f2fce03613e5a4c5eb530bd12d17915a2f5ab85e6968bd6aa178d5a2f5a404eb480bc02d13805a2f5a105e341b45eb51025e5a9b45eb45f65,0x3c3d02c020f910a3ec0992dcdcb4f80bd10780bd103649c1b3709c1b2809c1b220bc08364bc2863e8980364dc28780bcb4b80bc55298bc55330bd10aa4bc88aa,0xb0]
set_option maxHeartbeats 0 in
theorem s13l5_2:s13L5 s13d5_2:=s13g5 (s13h 179 68 [0xa149964a142aaf9994072bfda07f2c87f2ccc3f95e634b398504a6d157faf24a506925d7f86d7c88252bc9a13a95e2d9ccaf53dcebd212283419141c901c901c,0x48342fe40a8ed2bf8511d92334a09134a1204d2d49026d6141426dad151b339949035d9c37d2c9b4a0d26964a163c]) (by decide+kernel)
def s13d5_3:=s13s 56 [0x2702037071e0406ec09901b9160406e0c9c05e0e3c05e018051b9b00c06e018151a8060986e880301b8060406cc028bcdb017b02a2d000580d8001603e60785a,0x16b3602f1e48fb01e497b026986ed980bc68a3ec068a5efd80b9fb0178d0c7d80d0cbd1116037601812f608872f22c170dc2ab80bc21780bd82c17834701783,0x7f8220742ff0f72f10b530ed1085a3b10b550ec6885a3b10b480dc0085a3710b420ec2a368bd68d8cbc55b68bc1ef68bc14b68bc17242d1e99102d322168f53b,0x444902d1]
set_option maxHeartbeats 0 in
theorem s13l5_3:s13L5 s13d5_3:=s13g5 (s13h 216 108 [0xfbfa4fe14aa428bdfcee53fcc7423fc26cf647f37f2929ff50c74ec43be47fc91fea07f01cf5433d0ed140d75768287bf0072c038e01c34c006fc00dd89122fc,0x653d21cec9f5dfea769feabbec01f700f5aa00fba42800f395a03e608f456d40ff09007bd3803d601e712e97b0bd942bd4b55785fa3d803c6295e63a8a03413f,0x43e0086c67f8dede76873fc084dd8040e020f1d804069c55d057d2bc51401ff247dec082dd897a2007ec1451d02070101807fc03f]) (by decide+kernel)
def s13d5_4:=s13s 56 [0x64101b8004190370208320740410640ec1066c65e0830f72f1026b987688409acec2a24d65e0f726b2f4489027447902717f9098762111a4e88b204e201225a,0x77c3440e410730bc8820cbc10770bcd020cbc6820cbc106809c10680bc0020c9c0020cbc10740b80820cb80820cbc10712a5e8930832f0419098763410640ec1,0x1ee5e1311f44201ee66201ef70dc403dd01b8807b883b02201ee762ad0f727098902f000a5206e0414a40ec406c4bc40954390a8922f07b922f101872708c902,0x881ee4e0f7b84e0f7404e0f7a05e041ee5e0f7305ec4]
set_option maxHeartbeats 0 in
theorem s13l5_4:s13L5 s13d5_4:=s13g5 (s13h 217 136 [0x4ce537b24a15bebe5be51429b4ba234b26d2d36660d27f4b36f90b338de4dbe66de56f026c5e9b637660df3376b7a12ec5b3d88a4366050ec2ce7632239d8501,0xa2b51721670a75161494681419755a8acd2c9588496515b3f6ce76d114903bd6f909bd8169bd37939fe136a48226f73dca45931da3d11c43788e03670b0ac382,0x4934b9048d288d]) (by decide+kernel)
def s13d5_5:=s13s 56 [0x450138546817810a8978544c17b10a8978a8c7c2a242619854482037021512076095205a205465e0040d8cdc0881b19d91f481791dc8178ab401037156822076,0x8e40ad1323e3440c1c8d10307a5840acb0817845c815881b293837c813881f895832c815832c817b110b87ac442a1cb110a87a8971f1e58f881e597854661385,0x76044131d81109876880881d910220760442a1d8d022076044101b8002206e044041d0110107620f0b40883c3d320440f458e409c7e6409c1f240ac1f240bc4,0x220f0ecc811039020a92]
set_option maxHeartbeats 0 in
theorem s13l5_5:s13L5 s13d5_5:=s13g5 (s13h 186 181 [0xbcee4af490da484c10a57cd788d24b694552dfd1614452428fbaa4b77d14919b7fb7faa286d2425dee7244b52df5067b6fa85aed034ec64ef1f42ce821d6f9ec,0x152605fc35ff505f9b4992fb353b25f442411bf41a2d71d36a34645aa681b74bf2463d2fe463de1c26a1bd1a2434af6704c73b040d3695e6d2]) (by decide+kernel)
def s13d5_6:=s13s 56 [0x344041d8010106e207ea4e249204e2c9205a0442e1d9a022076044101981104076000881980022076044021cec0880909d844c1103b027040ec41e1481107872,0xc0085c37002080d800820371014562028bcd8815882a2d047902d103472f10a130ed108503b08d90271b39027342020ec4042033002020cc008083b0d1901076,0xa8660042a1b8d002066340081b80101466004051b9b0020666c0081b8010546a004151b823c01035002068e6e5af0040dc0084c33002130dd1001033440040d,0x4b9205689b1f2fd8f882fd97801]
set_option maxHeartbeats 0 in
theorem s13l5_6:s13L5 s13d5_6:=s13g5 (s13h 258 55 [0xc06ae034f006562bfc08dc06de036b001a5800d0c06ce033317f81af8033f01af80d1c06b64201ab90119917e01a980d3c06964068e0323018f8090c043e0bf9,0xbb02c737819bbb0ec2d442074604201cf8100cac01cd840e5c238065611c19c03930abc0e3c01c580e1c80d4c0811d8036f00706037f01b782ff037b01bb80db,0xd984aabc0efc7616a01b780ebc5a404ce0fe500eec076e03b301d780b5c04c60157007565d81d5bb117d8856f01534e01cb80dac7604bef7e20a074eec096c84,0x78dfc0f2dd81f3bb039f01bb80f8c07be0026b00af80f1dd807b603d7203d30955781e78073b0a079603c7760786ec43781cd8eea47a2d7f8203a7760756ed01,0x20700fdc007e6003ef4e01f5a700f8c07a603af01398059c078600e6c80f9dd81f380f7c51aff03e705813]) (by decide+kernel)
def s13d5_7:=s13s 56 [0x8158804c97b7102b6e205e21d0ac43a1787dc81587dc8178fe481592ec7c412ecbd13a3e239404e2047280dc4da809c4da4101b88e47c408e4bc4da3e207ee56,0x20f260020f27107882f0220f2f1528fa7102d66205ed840adb0817bf102b7e205e8888819828c8178cfc7c40884ac4f640acbfa3e2113e5e2160ac42c178344,0x5a9e1e996a2d3205a8f4091fcbc08becbda8c26372cd45ec5a931b832f517b16ab86a2af4c4e0055e4e2afa05e0455e5e2a71f107a6270]
set_option maxHeartbeats 0 in
theorem s13l5_7:s13L5 s13d5_7:=s13g5 (s13h 308 222 [0x197ee174038b47e207ee01c49bd203ef5537815ed4ec04ecec5242e94103bb01fd800fec1282dbf881db80fed3807f6003bb165fe97a8a97b38076e246f0b450,0x4a77b43d0b5ff5fe08264e3ade081e40842ceb782081e2fb6f00e4c90205815dd6fafa8077e00e3c73b389bc101c839dc1e9083040301c5a72a80ffc7609bc85,0xf8043b14042702043701428085e408560a08660042354042f2041f0228215aa8106c50109c0846041f020d8105c8a1544ba7609bddffb04256f00e6c07364dd0,0xaffefa2d7a02319204119c08c62a61dcf0a08be11008b6112d6022d863d004574e0225804530b7a84ba850447542d022184548113c810fc50112c088e0443021,0x122c02358121c0906044f62e823f811ec0239b5fc11dc811cc020d810fc528237811ad]) (by decide+kernel)
def s13d5_8:=s13s 56 [0x1bb512b86a0e3d44e6da89da9512b5504c6e89aa81b9a6a106e01a841bb504896816a4c6e880b51b816ab86e680b51b816a406e000b51b816a0873708982d46e,0x9f285ec447a5e0cb3cb2f22c452e22832ca5c3d085e2287a0cb2950f433a50b497a98bc892f4bd3b512b36a277ed44e10bd44e0a3d44e0d1d44ed41324ed4493,0x5e7168bd69e16ad3c2f02b4f0f415368bc0ad083e023412f020b9b47a640ad1e81041da3e07c8679583e433cbc48f1425623d305e282065e585131d912c28761,0x2902b47cb410e5eb42425e113b4]
set_option maxHeartbeats 0 in
theorem s13l5_8:s13L5 s13d5_8:=s13g5 (s13h 251 283 [0xf6ae82598a1650b04bb10e85a825824391412dc096604af024191410504ab0253804a3024f8409364510024b914049302479208f514122c08fe0477142823d89,0x340133c50104cb67e87f81ff38098e012accda821623a8094e1021a7a009862c127d388a25424382091404975413dfc10493017ed2825d90247aa1428097e04a,0x487182718cf1826f8871b0e026da3eb26a2b36826db5f446826982826984cf2ece955b5ba09aeac135ccdb3df7c563b6ba27ca02698a025f8b04b754285a76f,0xa1e04f702858128809d640a0e0bd83431860a060a09fe04fb0277813dc09ce16914304e302798013bc430cbf013bc082758a09ce33065f826f8bf]) (by decide+kernel)
def s13d5_9:=s13s 56 [0x9144c7a645261ea232287a44c8a1e99140873d32282427a1136450f4c9c143d0229d0f808a3c10986408a084c0004504230a3c107a0428a5e056901b8002b46e,0xd85d41143d6c0450f809204bc096c4bc226e0a1b811414760450834f400a3c350228f1022800228f1154811478982810ef0f4e0a3c3d07c8228f124082e5e1e9,0x406e0e30450ec087c4bc0011414866c0011443000451522bf00286e0008364dc00114408c6c08a1d8114547a2822a5c0450454f80920cbc5021c484dc19208a1,0x7d4a178844a178114b0760d10450ec502d4bc1de50bc19208a20430718228810d98a2037021f1]
set_option maxHeartbeats 0 in
theorem s13l5_9:s13L5 s13d5_9:=s13g5 (s13h 233 146 [0xa66052f024189f4af411fc0a56034302938148c0a3e047b019f8d7f032f018f813bc20636051b01958145c0a36032327e882898145c0a261bc13fc0c827d8cf9,0xc01ab80c9c25e80a8e054309f00d4c09fe04146c069e4dd04fb1ef829f813dc20916034b00a76103470235805270cbf82798f7e5fcbf3df0487026b814dc4ba0,0xff442824780dadefd02af844156c0aae053f0287814ec0a56055302a782ff00d9c0a0e0033302a98052317f940147c0a9e035f02379f74152c06b60503204146,0xf21ebae82c38282c1917415dc6fe20afe0a06ee47d05733cea057b5752bfd2763f87f82bb815cc0a8e141fe0adeac10ac8a080dbc1fc056b14159c5049302b19,0x45780946af6fd04a8127d5ee3a071647be024d80e1d5e0706a80b2e056b02c993ff60b1e480e0c5059302b38058f00ad60125c0b16056776917f94057]) (by decide+kernel)
def s13d5_10:=s13s 56 [0x428a5e145404e0028a4e0028a5e1458a32f0a2da2f00145106e1a31452f4e0450f44e650bc088f4bc08ad4bc50ac4bc08d2cbc2aa08a1d842c1143b05182287c,0x2f1a5d02f4444528218add3178ade617a215b979115b978a58107623b285e00505084336005042180145421140036441bb600286e282841d8a2a107a6828a5e3,0x14327002b5270034b270aa80286e10b0050dc19200a1b838c01437001f127141570dc5052037442828dc2fe3e17f145e3011f4e2940f447b40bdb0a503e15ad0,0x366a1b8d000d937360d92706caa2506caa2700]
set_option maxHeartbeats 0 in
theorem s13l5_10:s13L5 s13d5_10:=s13g5 (s13h 232 228 [0x16dd1e5a820a2e05b302d7816ac1614b05a74782d182b7b7820a2e02c2826b812dc5baeff5012cc5fa0b3e014ddd80a6628095e059b00a5e55e812ad5e0094e9,0x82ed8166dd82eb8167c14175c5105b74882e58174c0b6605cf02e38a0b5e05cb482e1ab280b5605c702e1816fd58217914111c4c7f82dd8169c09769aca02d18,0xea45056b02f5bdfd02b381003bb5403b302f380ebc02f180eac0bbe05df02f38178dd82dd8152c53b05df1d882b18012fc50176c50166c0bbec167c37e80bae2,0xee060b02f7810cc505c32057302fb8a0c0e060300bfe11c402f98a00bf6016fc0ade05ef02fb817cc408c04472282f78b3b0b1fe77523f975e8affdd1003bb75,0x185c914184c14183c083fc171c0a]) (by decide+kernel)
def s13d5_11:=s13s 56 [0xd600a1b8314014370017f270017f146e6c5051b80180939b00301371414a8d414e00a2a450b98028a91414600a2a450008b546a282951b829c014370b980286e,0x4414650dc5070cbc1462c65e0dd285e183285e0d3285e23d245edc3625e282965a1f74bb2f4538f8be5013838c7c49c47a809c5f23e1f14c4e8a51f00dc50d81,0x21b30873b0270366768ab1f4e1c52d7e1c52e0e2d82f2ff8fb31e497b314986ed85131bb61a2978ad53138aaff143d7e3432f142fd2722fc50dd1523e2b3285e,0x896763b00603274568f8030093000d98a370]
set_option maxHeartbeats 0 in
theorem s13l5_11:s13L5 s13d5_11:=s13g5 (s13h 241 382 [0xef6211ffbf6a2e912322869fe0831dbb06370317818ac506230319818bc8a458e4061f05062b03138914123be0c464440c10a030f8b4ef81143061b0975e8af9,0xed3fbb6a1ee9de80fbf827fec1da7fa5aed0547ba02838420c861830b8190c221465110e328307b5a83a0c7e063b030da5bd963fc06371418fc440ca0c7ee6a1,0x8ff041068192c3527f7ef5051a0c38fe830c3fc1071a0647089fba668d081ce17da2943b5e0219e3ffd2b01c20462228f4821a123afac06434e1c03010439d2c,0x105f510d410a8d4288e099f8859ef0df9580a7fec193c0c8e064b20830193c0c8e]) (by decide+kernel)
def s13d5_12:=s13s 56 [0xddd8d81d603b1b83140763700605146eec2951b829c07637005ff273028a2f02ed60edd82d4bc1dfd8bc0bb743e1fd843979c1fd978145797bb0819796764c76,0xc0884cbc6801119a801118a3745d8f8d30396800588a37020b1787c041521627c00082c4d84123a8b917668b72f6c8b52f7e8b32f06ef62f458d82f069f62f00,0x62f6c127270938a27000424e6e04e049cdc8849cc1b9609397916212737065893979111f9388fc9168011f938111f97b111f968f347c8884c9c0084c980084c9,0x8b743e161032f2c2c98ec896163b0cf9]
set_option maxHeartbeats 0 in
theorem s13l5_12:s13L5 s13d5_12:=s13g5 (s13h 167 404 [0xc268165169b4121c4a4a22bc415236d792149a93524473ebc0704a90856c42c45a494adb06516b1019c2d44203449010a350a243f8e76350a1682f41c2ca0510,0x3509a0294e37142d36c34a0c83461b592806d7456f2533c456e22d45a]) (by decide+kernel)
def s13d5_13:=s13s 56 [0xf49c68015c9b8ae45138010492801049380304938025f93801614210db001637022d60ec582d4bc1de58bc0011614866c00116437e0058dc00115c9b81161476,0xc394f8c8104d9f0105484d9f057e613857c91798349168374b17834cb17a2fc264bc0371636075802c6e00c164e0c50058dc0061451b8b0a546e0a70058dc022,0x5c09b2550e5b826cb813630e4e11909b2713e84d970104d8639f1a0209b3e0209b24740413648f9f0104d9d0d0209b3e0209b0873e02701367c04136f0f80826,0x19826cb9f826cb8c1e3e3fd09b2e4608f826ec15826ec17834426cac136132]
set_option maxHeartbeats 0 in
theorem s13l5_13:s13L5 s13d5_13:=s13g5 (s13h 185 413 [0x51069b17b15512ec145069b3681a0c0d2606873b4a0834b84067f0349841a3c580d1641407100d0e288afa8a711d82202020392d068356220d062c19fd0dac91,0x1bf06af158b98c40a00d7606af00e035ba701adc02088e0d4420359841abc0d562c1a9c0395edf589f2f06a77bf9ede220d46105e14122834fa704ec07040450,0x28823de20ef880e2141c40d8606bf1bf06b3]) (by decide+kernel)
def s13d5_14:=s13s 56 [0xc810529e960529781243978124297a31c7c23214a4e1b14c5e443625e1b1245a343625a8c51b12f0d8c6197845c6c4bc36368bc14a36248f53826cb412a1365a,0x528a37360014a6e0014aa8d411e00294d519200294dc0029491e8294517823c294b414a4841c892c294b40829491c81052923d1a0414a7a0414af0f4c8294b4,0x27024a6e6424a5e4424a60dc24a48c1e96092978494394bd19a60bc0184c9d1963e00c224c0950a52d660a52f0da852923d05292406a0014a48d46800529a80,0x30a982f0ab926979612697b6092938204494bc0049491b849451381092923b]
set_option maxHeartbeats 0 in
theorem s13l5_14:s13L5 s13d5_14:=s13g5 (s13h 214 433 [0x225ee44ec77c529014921c288aab9ec268382022a95e0c7d7533cbf3df0401a2d2bc072514293388b510d429250552bc567827c2859c40aaf4378d6099f8d410,0x28511c1045e0d451685a9aca489014bc42cac2f55116da0d6fa894940b10ef83be350447120ac3825648a0933c16f612]) (by decide+kernel)
def s13d5_15:=s13s 56 [0x924923c0e53d02081487c64d121e991a487a1470490dc0a33cbcc82a521e8124e87c482065e589131d912c48764449a5e24d245a3449a5a24d6152f1a24d307a,0xaf9b8d0015f370af8a27002f5270061b27006192700081487c129485e482891d82fc517840521792247c0985cbc092583b240b52f077a42f028d12f0248f0,0x14d3706280486e0090512437c00905218005f8a3736009092180245449149052a3705380486e0078e4e1010090dc11e680244500489270015f246e002bf50ddf,0x85d21380040a43609480486e00909544100dc90d81d60121b920a6938024]
set_option maxHeartbeats 0 in
theorem s13l5_15:s13L5 s13d5_15:=s13g5 (s13h 197 445 [0x38780a5e20e2604070f1443be08877c1158385844d7c37b0652070b76149680e038388f425d3b27d2ca53a17ed83819bc07075b5b2bd070321bc96a6783789f,0xdd83a3903a181d2dd83a399a0e7e4ed0074300e7e28877c86839d8073b22b072f038d841c4c20e6eaca0e66072f08395ab2839381c8c0e2e071f16a038d81c5c,0x400ec601d4c0e9e074b08073757a46deea03978075f003ad801d7c801cad501d6d501c9c020eae0723080e3eed1a03a381c6c903a9bb0a0e2e2881d3]) (by decide+kernel)
def s13d5_16:=s13s 56 [0xaec7491a3648d1f04aafe96b346a97b60d097bf46997828d83cbc1ba92c1d92580b53b0bbd82b06ea42f0bbd82f069a42f30e8f9874264bc9052c91cb7242472,0x3424e003425e1a1a05c043425c043425e003421826e8db0c1271a003be6a003be28dc018849d1b23e34c3e5a8d71f00191146c0032228dc0010c89b001b4938,0x9484643048d1c63e0018228dd1c200304dc2361824e0008304dcb0304bd1be3e0df0c12706586097a3747c60648b400c0c9c08c0cbd88c0cb49163e1a1404e0,0x591ce5e19f7c5e0cb8e52f04a86]
set_option maxHeartbeats 0 in
theorem s13l5_16:s13L5 s13d5_16:=s13g5 (s13h 148 429 [0x5d4420382251035041ddd380eee010ba80ee611580ee6141c19c2885e1d83be0b4076b49bf076703839761641dbc03b58076710e4ce228144710c1d4075f5490,0x3c18870a5682f16ff11c280f06a1c077f20b501e0d501dfc6382038dfe25595ce08de02dfe20bc8711]) (by decide+kernel)
def s13d5_17:=s13s 56 [0x7c6e011d24e00f850843004c127027d60ecf82d4bc1def8bc0013e14866c0013e43027c28ec09f743e00046d26e045765a045765e7c2065e58f931d912c7c76,0xe001613600161146c6c00584d811e00584d8c4e48b51da3e0dd7c5e0d37c5e01b9f1b03ac03e370062527062807c6e00c464e00c4628dc023ac9cf852a370538,0x922d1a1632d0b186c9789047c4822c65e1638ef2f2dd8b19788647c2c64325ef02c648f41da2c65e3ff1632f120f82f782192f04a8b09684645849c0058491b3,0x1ff82f076006a64e046a65e4911f0b1a62f221632f0b1]
set_option maxHeartbeats 0 in
theorem s13l5_17:s13L5 s13d5_17:=s13g5 (s13h 202 481 [0xc924af01c99c28082101c41653615e0a515b04a08a2f420ef0b816516fbc2e505906c47157c8e22b01c5ef105e1529c2ca0a0bc44715a220d6ff26a1728bf51c,0x55f25799f514a06d78a41539f5e145a48b4a0aa5782b3c13e0393cf9aaf36891b73e3e466d7e79b45173c9b35f33af01a3582249363eb]) (by decide+kernel)
def s13d5_18:=s13s 56 [0x3b4bc1da20ac083b4ac083b4bc1da60bc2a21da5e0ed0f72f0798f83cc3b4bc1da4325e01e03b4dde03b441d81780ed3b780f32f247f8271ff80f06e5b9f05e,0xe090839125f82d3148f98a7c1781780c73d3405e0f40bc123902f048f4681783d02f0f0f4cbc169902f07a044325e8f1f05e04b7e5e59e0bc1da809c003b49c0,0x5e00c564e5c11f04af82d66f05e8f31f78b05a1b5f048f4233e09de09203500f048d4680783500f028dcd80783700f0a8d411e03c1a8078247af028bc11fe0b5,0xb0594bc2ca1ca5e8f530]
set_option maxHeartbeats 0 in
theorem s13l5_18:s13L5 s13d5_18:=s13g5 (s13h 276 488 [0x7ef5791e0fd607fb2af107f704038ac44b2850200c0ffe07fb03fb9155783db81fcc0fde15783db81edc6d01fad501f9d501f9d35e84b2b7c390145af4509af,0xb03dd820bc106607bb67883fd8450af4105e01f6d5e548201d9e2395f5020ac104e0823040f84200c0fe6af2810368f4102e07ff15095e102614101e080b28f,0x214c9014084f00425aa040f81f8c512d6108e2840d80a5604218081718e080a2d57d4083f05020ec2a95e0c7d7533c203c10661f7c10a00fd607df15e106e008,0x1567e78dcba810d64f810d613e02086a24141f4c8adf0c407d30433828841fa710a8e095810c614010be085b19e042b820ac154109648209c50857208230ef88]) (by decide+kernel)
def s13d5_19:=s13s 56 [0x58b886cdc6a2b171b962e1979710d9837182922d1e78f8f3cc179618297845cc14bc1022ca5e002ca48dc0059451b823c00b29b810b2923b321652f0b292307a,0x8f4c8d2e3d0a3825c6e04c5a5e64152b8f40971e89b812ee87c0448648edf011219d890c21cbce090cbc4861ca5e644865e049265e5c2065e58b931d912c5c76,0xd823d71b8047c9380040ae3e094ae2f2618a2f080ae2f025d60ecb82d4bc1deb8bc09004bc09715e9b812e78492409714bcb9e0729e81040ae3e028f72f3268b,0x4c3146e011f64e00b9512452e14a8dc14e0171b840402e370479a00b914]
set_option maxHeartbeats 0 in
theorem s13l5_19:s13L5 s13d5_19:=s13g5 (s13h 163 503 [0x64221116020bc110e08832ac428ddb843f8a15b810fe6e043b80a10f6a8debc1fdc10ee0873010f64821dd9e67810e6086f08821bd9e8404b6f2ab42254fc8a,0x844f9bd46e108e2b70210c107ea8dc6e10764855e2112e6c0226c113611b089336957b70897362d083704458aab1088f0449820bc111e6c6c221d1f5a7c42811,0x8bde045386c215c28214c26c228cd8109e29d2835b0228c10962bd4d]) (by decide+kernel)
def s13d5_20:=s13s 56 [0x9884cbc1bab8bc1a6b8bd1fa3e5dd1314dc0020571b04a402e37004012700dcb8d81d60171b8031893970a693802e14d370062f27062ae27062805c6e009864e,0x70108901c050842b601c04214070542113c05083a8d180e0211261a20ae08c34ae1ba3f0d31f85a8fc06e26800a9106d05d0ba2063f5898ae89615c2563fcb5,0xa28b119e4147e1a219657c43065d44c6e4f9031fc808fd8d437c9ec661be4f0c501c0d6d9c7033f014a8d6e382a3585380e06b019b81b407018136b645c0ce68,0x2263927c848fe41c7e19760ae1]
set_option maxHeartbeats 0 in
theorem s13l5_20:s13L5 s13d5_20:=s13g5 (s13h 104 534 [0x8385ec22bdd9d84558bd97b8fec22bc115e08ab68e21a8511b9412cfaf06c1ba8114e1010de4372bc963d115ed8ce3751b106ea265d40392dbdc3a92d88a80bc,0x53822ec0a]) (by decide+kernel)
def s13d5_21:=s13s 56 [0x5f8da8867c9e8b14e35a0198793c37e4349d10c3c9e19738b6c7ec7a4f0cb1e12db1da6393c32e42cbc61f709e2aa1be4f1550cb2b88586f93cbdc7e21619657,0x8871cec22e57e5e1172c12b13f881979613fa63b22584fe7619f4c7278cf8ee96c67e43cbc33f38b633e12a5b19f1f92f0cfcc27b20a627e22fd27a24c927a2c,0x9b595e707296e4447e9963f5c9305e1c71032f3218e397867471cb457e6131b8d160983d2e3982f1e9982f2c1c74c7644b071cecb0afcbcb0b04acb0b04bc22e,0x6da89619cdb486c9e0172c9e22e01c19c45c0023288ba21573388b]
set_option maxHeartbeats 0 in
theorem s13l5_21:s13L5 s13d5_21:=s13g5 (s13h 106 309 [0xc22fc11760231c119608bf04638a045fb3c08c3045f822ecde9b8117606f08bb4e146ea2eea045b822dc0b708b755022eca22d45d8116608b3372d60333bb9c9,0x508d7544046b84707b01c08cb37811a601c6c233c27c231cded8508d3378467808c3378458cad]) (by decide+kernel)
def s13d5_22:=s13s 56 [0x5809e1cd6021075580ba1d563c2dac4054c7644b1014ecb1254bcb133531d912c4cd3b2c26f272c26f2f0ceac2da21575867586d657649585758c8e576455857,0xf64b404f5899019d12c40670c958570e3585764b1fac0036e675801c19c00e193d600546b5801319d12c0067580101b562a2d9b7ac2bac1b72bac0872bac7057,0xc4c678889619d12c21b33ac9c5b21b64f279a8a258673514cf27a25970ce2aab0ae216b0aec9a3f44b1a19d6582b868ac2bae68fc32562033871ac40670d3404,0x583025744b1344ec8962039d912]
set_option maxHeartbeats 0 in
theorem s13l5_22:s13L5 s13d5_22:=s13g5 (s13h 67 559 [0x241c120ea81206a81206a882061840c3023ec823fc11ee008ff047d823dc823cc0479823bc11d608eb22846f8239c11b606a08df047181b94237c11b61b9673c,0x47ba011f2eb7090f12632a12165d94]) (by decide+kernel)
def s13d5_23:=s13s 56 [0x460011b403c30690009e184480dc08da2afb09e6d6809e1922ae4f9131f8c1982e8ce8ab96d32d615d32d315d64e4c735812a98e6b3315d60fca63b2c13d4c76,0xe34a00c1ad024013c01818136862982d86480306d1930060d292e3f6c88c19cf5c7e8951835853982d9a0008c22400214610ad80023085000951844fe0060da1,0x5c013db3830670041a60d6019449e2951835b85460d614e00c1ac0165983580915546b3414600d6007d49e146289e146e09f380183580cc60da0040c9e0102c9,0x314018358ce9a006b0092e4f1f30060d60054c9e59a00c1acf]
set_option maxHeartbeats 0 in
theorem s13l5_23:s13L5 s13d5_23:=s13g5 (s13h 89 580 [0x88c61b5dfce37380d2dfc9d8b6776decdaefc108d1360e34ec48735a762444311339540380d6f1931bda104d91482520392838841341acd9]) (by decide+kernel)
def s13d5_24:=s13s 56 [0x8982d9a1032d9a6552d1a655307a3438260d46a45cb433bd0b633a3f65a653404f2453080d619232660d616a809e1921324f103404f6531fa2193306b245305b,0x197840e613e46cc16caaff183c982fd27a21a5306b45f8c1b5120493d14e306b442064f447aa60f88a464bc1a288c19c908196c920596ff1230798888918419b,0x30f93733753384a87ca639a20f94c67441f26ea670f93734c67921305b09513d307a9c3ba5b13d1dd2f48f88197a47440cbd3840cb612a2065b1f91032f09e88,0x68113a9e8105493a9e8113a883e029232f1b99bb93c254ddcb688ddc9e12a1f26ea7]
set_option maxHeartbeats 0 in
theorem s13l5_24:s13L5 s13d5_24:=s13g5 (s13h 81 586 [0x49f824fc25ac64719ade3637024edd876e38db71049b910d6f076942b7a6b7d4093724126e42b3c13e27c4212669c0933261c6c48c4f8903554538a52]) (by decide+kernel)
def s13d5_25:=s13s 56 [0x104b9f0149497844dc04b9b8104b8a3b029272f02097e87c000825c4230110ecc37220443a6e0443a80dc00110e9b8110e8909b813821d37029252f34044ea7a,0xb81109a037071820973b000412e290cd8002097437e0012e6e000825d0231b020973b04b88a970104b88a9f0149597025c21c484dc1920825cec2ea0825cf5b0,0x78554104b9d842c104b9d828c104b9f07d425cbc42212e5e0525e5e0412f60ec1a20825cec12e16a5e0ef0972f0292d2f0648209740860e30412e810d9825d01,0xd020b93d05c872968105c8729e9905c9699020b93d020a90b93d0249b2f024992f020b90cf3b4e0412e7a2730972f029332f04b95897814989]
set_option maxHeartbeats 0 in
theorem s13l5_25:s13L5 s13d5_25:=s13g5 (s13h 195 592 [0x8a06fbc4c2196c3acec3e22565a9ecc01f61f101ac440682dac5df884d2f12cb25b7e4d11b073d5a358b4a259406945de4d2ca5f8eb2492c8a0a91743af24ee4,0x13459e22899e7bf9f20828809a6d2bc6425135a285245de7e2025f6205f758c8a1df1a82bbac5da5aafb910dfbb40545a32b106af788b4b5dd6498232]) (by decide+kernel)
def s13d5_26:=s13s 56 [0x790e52f323792f020b90873d02701727a041729367a041729327a0417219e720417219e7a04172cae7a0417218e7a68082e4f4082e491c8105c923d7c0417272,0x8107dd83b07d85a9783bc3ecbc0a4d4ac083ede124907dbc0e53d020810fb3e32681f67a64683ecf428e083ecdcc82a43ecf4083efa1f011bc923b02706f26e3,0xdb3d023dbe87c041527b27c04cb3d0f8082a5744dc082a527cec082a534cf808c1caa09e1210911470420da0010a108500082b44233600046d00f041b4149b97,0x8547615242a5b0442a5b647a25b64cbe5b049aa5d640ba1e4132ef43e0265be87c05d101b4002e86d64153d0f209e743cb20a93]
set_option maxHeartbeats 0 in
theorem s13l5_26:s13L5 s13d5_26:=s13g5 (s13h 176 606 [0xea5bb6a6e1a5e8e5b21a165617885a88b4d2ca142f10968228554d98f2fc4685a97f11215e47884ac615eef92c2febf3ea4961660aa57831f39f5051627e3caf,0x4ce9603926d366767b909834f6920d169be8282fe505fca0bf01a4383231f916ff424034080d56974366976312edda5e0c12f472fe17e2d21ad]) (by decide+kernel)
def s13d5_27:=s13s 56 [0xc34451c119c3bc51c9e28e0998cdcc815839b20b52db24d92d8a389093d934121359e18fd90ba96c3bc7e22628e4f649ae5b64d1c1ac2a4454ba09984bb2723f,0x43975c0409741040bc3cb29c5b93f1fb21e12db21a52db26930d68993435b2b05b6927a5b64d0894f4c8af4b6c9034b66a4ecb6c8d1279e885c113451c118799,0x9e09e5839bc0b52d829417873a46813c4888abc2e843bc247368e1e1adc3c2473047baf092485d4394b641a1ca5b3dd781ca7a215785b4db12127a6dbc2d8408,0x9c2f09e81383d53e089b83df37023df147604e02fcec67a00]
set_option maxHeartbeats 0 in
theorem s13l5_27:s13L5 s13d5_27:=s13g5 (s13h 83 625 [0x50bc42965f3068a6e8964597449c6434f6a5030456a4dcee1ad83641762385a8c9a1da92488e0d4b397b43a558d0a2d0a0d244a0729b81404]) (by decide+kernel)
def s13d5_28:=s13s 56 [0xb82467fce09e4162f704164f044164f042ae19da0214671130428cfb010a3a821e314760429319e20214671137028ce0821c519c11069239853822b827030a76,0x467193704f9c09c1ac9cdc13dc15893c126e93c42c1383385182706d211704f0d104e0ce1dee09e09c12b883706f65704cca570e304e0ced813833a6bb827889,0x864b404670c90410e671750448a731750008d62ea16a5b175052867a1750448e608914aed360236ec0448ebb010439b76022c53e6c087278d2b827a6e8be2382,0x8737b2b824d92473042a65d019811b43bc4849e94210e2426e20b08727]
set_option maxHeartbeats 0 in
theorem s13l5_28:s13L5 s13d5_28:=s13g5 (s13h 90 635 [0x1b9f9217d8b41b22120efc14ddb84c1df82149224039d88dbf4ad2fb48bdc885a9cf492fb44a56fc525f686dfa4a47268e4445a29bad7b251]) (by decide+kernel)
def s13d5_29:=s13s 56 [0xa93c3bc013c38c002328004290214a847e001056a046020ad14766c082b4ec00105f9d8d023073aca388a9744556ccbacce22a5c3408454ea0999c454f928a3f,0x144ffc0137cddf810a33800415a290cd80020ad437e0015a6e00082fccc00105f9ba700046b1550008ce21600119c010893c002b0670d10008ce00104c9b4005,0x10a4280043c6290cd804a499db00049c2866c08519c10a54670a70008ce2e600119ca84013c11288a33800461a676690008ce0060c9e0850db99c7cc00235fe,0xd021c1371a049a67c0448a80ce946809e19232608cf98d7d01b83273023382b080ce1de809e9463fd80]
set_option maxHeartbeats 0 in
theorem s13l5_29:s13L5 s13d5_29:=s13g5 (s13h 102 342 [0xb0aa0517827dc2145e05da040eeef7852f10288c04cf8a1456099f37f884f781760aa5518e082f7a056b051384256c524288c2144e2d6252f0a2314464101ac4,0x146e11c0a33005198aaa050b812140afe091b048f8057]) (by decide+kernel)
def s13d5_30:=s13s 56 [0xef3b3494b2f021a7b0760d10434e761a70b52f0778d3979a021773b3434f2f0518224712110448e738112398f08224730560ae0893fa1f0d023d93e021fbe87c,0xdb0760481f60ec0a554ae1a616a570dd0b52eca985a97a5442d4bc1a608ae08374ba1df309e883bc9e1df29e5e0ef94d2f02225b0762250b52f077912979a023,0x3819c08f25ef38b73811f19e89ce574bd2b65625e04cd65d04baa570a304386750a3046fe7c1f51c32b8facac97810e195c84655cbc08376c1d538c1583a8237,0x17e20ed2c6009e3472c220dc00414508436c0020a6e4e52420e44969ca5a95f0912d4e042a679]
set_option maxHeartbeats 0 in
theorem s13l5_30:s13L5 s13d5_30:=s13g5 (s13h 108 203 [0x50a4f22846041f80a4b014860a47041d8b380ede04a024f8292c147607670148e049b051f8290c1401d9c147e01dbc14762804fd805050fb3f077e038146e9cf,0x2880e08080e08080850f90817614c62c285318297c06760a5b3bf80e050180a57014a619cac1dbc6fc6f38]) (by decide+kernel)
def s13d5_31:=s13s 56 [0x450843360015a210c002fc4198005f8837001a1106ed800b14ddb000569b805810670013220da476009ed0508338f18a107666f14570a7105766d1f8568a1076,0x1a7b020ecd05dc41d9a2ec9788ee59cbc47634e5e3438220dc6a594bc0078c508430066f146714a8419c29c008338066d279288a10670061a20ce003749e002b,0x92a93cd08da739ac527393c29c46c9e2365964f11b0bf270f088d93c69446c9ece23f2539c5b96d1f9298d296e222253339a96b2d9bed81076969b0570d31057,0x34d940da1bb40ba6af309e88d5c9f41354bacc3d0bace62364f67111b2788d]
set_option maxHeartbeats 0 in
theorem s13l5_31:s13L5 s13d5_31:=s13g5 (s13h 78 478 [0x537829bc7620db0c45d80821517d45b618bb0240c0214d6283dfe05358b29dfe77f8d414115ed9d08ab29c12f2cb50b0267c50267c20c90e201]) (by decide+kernel)
def s13d5_32:=s13s 56 [0x6e8815a28dc7063e0017f70dc002fd01b0005fa037000bf986e88002fcdc59e28bcd8b3cbd3a80a99e671f1d03d326ce2dd01532ecb78ff6162d03e221a5a067,0xf40022ee1a84ac00459a80045923d0458a2f047845968007a97804ba93804b993855400569b842c00569b804b893832400569b838c00569b82b455c370568a40,0xda20228aed8404ae025ec9c025e49c025dc9c00204354f82521aa5e007d25e383145e1010d52f0478c29780045cc3544001166a0011680d011628b40022c3d4,0x102a8f214e28aed829cae202cea5e635004f08f1e1006b633004f08f1a5006b101008]
set_option maxHeartbeats 0 in
theorem s13l5_32:s13L5 s13d5_32:=s13g5 (s13h 211 576 [0x142a5c150e02a3c26c2a2cdcb0a8347c05b28513a3e053f80a97094bea142a4c151e0a8b054382a402585118a82a0c14feaea59c2ce053d829dc5029ccbb049,0xab301659c0ab7005598b02a6c08155eac02a9c502d3bf504280d4102aad5942a9c5942a7c238540855180a9b4e16054fa3d054da0f4a0bde90178215260a8b,0x5fa148c18157e9c298e882fa8bde596702aacdc2a9c5886ca15766c0aa3163c2aec9b23c145e8287bc28852b02f]) (by decide+kernel)
def s13d5_33:=s13s 56 [0x28bc4f25865e21f2792f0aa80146710b0028ce00511099c9ec00a33a748a27b3980278097d278648014670e30028cecee289ea86049e89512358a544f0a7004f,0x96009149f38512e70a27e6144f4dd144f981144f141324f97f144f081145d193144f1a5144f2552c32d90f96596c78c55c370f18a406e679145e883c628dc612,0x409b44a6613d109493c4a5a04bc03733f9b406e41136875b3e93c3ac013cdc4013cd00cc6d34013a4d6883149e18acf64f0c5004f1290080da013b49a9d600,0xcc48da3c20091ac0040a63680081986d8800204da88]
set_option maxHeartbeats 0 in
theorem s13l5_33:s13L5 s13d5_33:=s13g5 (s13h 84 688 [0x43d8ca77f222bcafaf1af52d21c2f6b87067136b476a37e80e7625ed7620853c0600d9101c2e9b5a06f75a6d772adb35114ed37da0]) (by decide+kernel)
def s13d5_34:=s13s 56 [0x3593680cc3ba6d2d10198da0332099b4013b934013b93c027893c015993c025493404c193c34c004c9b4004ca779b4f94004c9b4004c85a9b434c013e700246b,0x8005fd4371a0017e6e0017ea8dc01a149c01a142fcdc002fda0cdc006842fcdc002fcda4dcd8005f9b8d002cf35002cf146e6c00b3cdc01a0c9d3800a99ac066,0x9560022cdc00f9c9c0370569b03ac00569b804c393831400569b8034393803438a37360ad146e007064e6c00e0cdc15a2951b829c00569b85cc00569b804c293,0x2558008b350008b3e7350008b246a0011750d5f000459a8d0008b350008b146e6c0022cdc11e0022cd4003d49c0022c3d4dc]
set_option maxHeartbeats 0 in
theorem s13l5_34:s13L5 s13d5_34:=s13g5 (s13h 269 691 [0xbc15d60ae71da331c354682815c6a8aba02056f8a8285a8914471158d815b60f9d8856dbb74ec4bd97b946821dfb63bf1b21c3688e0a31c0ad7056b847273fec,0x7170b2d061606af2d40aff54145af2d057d8af33e71b0af300e26c11588a58bde52ca08a80bc2942bdc215de0ae70142bdc768c0aeb544015ce6ca15e604502b,0xc085898b040b33020a165e13e0216560b2754295e2220a16460b1f19e2583285878072a82c5c905858a16163600b17540b07057d8a1626040161e0b0b37c30b0,0x7be16560b27542859f8af102c4057dabd67a0a16460b1f4e170b3b15e142cd]) (by decide+kernel)
def s13d5_35:=s13s 56 [0x6a9b823cd000d5453608f0d53700185246e3400614dc0061551b823c00c29b804c593800c2cc49b800c29f39b800458a3536001166a001161ea6a001168f66a,0x94800d537003e92700dc1aa6c0eb001aa6e0131e4e0d514d27000d514d370098d2706286a938314006a9b801c18a37000d55449141aa2951b829c006a9b84040,0xb370035b5449146b62951b829c01ad9b8404033a9b8d00993358479a0049e8a0029a24ce20200519c23c012a9adb08080338479668035cc88a27800810d5360,0x546b999544f0a70046e6d9970a7006d0a70028ced829c019c29c04ca9b829c02ef9b802a237368538a54671730028ce2e629519cc2c52a370538030b370b9803,0xd38]
set_option maxHeartbeats 0 in
theorem s13l5_35:s13L5 s13d5_35:=s13g5 (s13h 236 715 [0x34f816cecf0baf285b1902016ae0b3f2863297a100b5f07bea20b5b0216a62cacd416ae0b5305a380b075474d2e169e0b4b57882cdc510b4701605a1849f4164,0x4e61820f7c1a8c616c60368d88d6cad85bf82deca18cb0b6f288349b0b77016d66c569ce32eb5b02ddccd3a0682dcd9e84a16c60a82dbc205b58a5b7ad2ea162,0x544185c78a171e0b934e05c7aa05c5bb51865a6d47188b8c02e1c7ba7fa82ddc50b7f080b731221b95e49cc32c2dec22abc6c2e0c05c8dd406b658dce0b6a093,0xed76510b9f0d6845d6d85d382e8c173e00b9b05cb942185c9842e5ca18c8f]) (by decide+kernel)
def s13d5_36:=s13s 56 [0x91cb35c13db3824676c69c19cd545e0083491ac0040aa348099b546b00aba1ac52a246b342951ac95452a3590f8a546b1e314a8dc4f22951b8534513dc2a246b,0x9ed878c51b802799f59b9b004ad377e009c26e00e0204da252e09e01c12a88301b9c1b6674013dc0a693c033293c315c13db383eb33b62cd70676df9c19db1aa,0x146ed80078cdc00c2451b8013c9619b887c013c9b800408db9b4d54513c7cc00a99ac7cc512c7cc012358f98a27b600bc66d9a1004f6c00204da0267c9e59a28,0x2552c335cd280146d129144f21f005966b0c5144f1750028d6d160051ac033c8a37009a3]
set_option maxHeartbeats 0 in
theorem s13l5_36:s13L5 s13d5_36:=s13g5 (s13h 144 746 [0xda88daf480750a0d2b5dc897b41b61a8d04af4206a942010429b7fd897b0697dc80e76294dbfec4bdf1e80e7633d834da8d8f9b6d47064f7daefb16f7310467b,0x4bbf068482dc4706a092d65d40dec6b6cba6aee41a22bfb16cd3d01cec673fec2f64]) (by decide+kernel)
def s13d5_37:=s13s 56 [0x29a6b340371a4d00dc6b341d600d618a026acdc18a026a4dc18a0093cdc6804d39b831400fd9b8d1a4938d003493700081146d01b851b4012a923580144ee6d,0x7580246b0eb0135e6e0eb0135a6e0eb01b8da82a1d600da0371c39b03ac01c39b806e3853607580385373468a693803468a69b800a592cd0014b359a14d259a0,0xf269a54b63f62965a3536e5af868704d4383d09cd264901aa6d50138375013c4a404d99b44a403409b806e24699b101b8da0373489b006e68f3620a80411368,0x9bd1f9a217259f68a596c52da54b73762965a347da5bcdd0bb3723f5d3e84e2c1e85e14be85b344fbd]
set_option maxHeartbeats 0 in
theorem s13l5_37:s13L5 s13d5_37:=s13g5 (s13h 145 759 [0xe31ec96d126180d449b96291b1369f21c4986a5b91c1a8d89ba8c7a0b2ed490466a08a9c4da6c243b4f46093fc328340710506820b253523195e821f53bf96d2,0x9c4038ad9c90978620ada8488c1ba80d0978602480e71ec8e57c]) (by decide+kernel)
def s13d5_38:=s13s 56 [0xdaeb8fd17e2467446e248ce36bb09e95f309f38204b798204bbb0204bbf8204ba9ea4931b93d495c351698a596b705c96885c513c85dc13c85e7049c23337e4e,0xa5e3ef0992f258d82f06e8d397860c69cbc94a3e0d31a72f0bb84c959a1a68bb9d9a0bb9a79d83445dcac2ee1325e6869a5e35db05e0d135d2f121532d922772,0x4bc1a69f65e4fb0b52f2f284c97834d3e4bc9f216a5e0dd0992e8c184c97434ec15c34434cae9ef60ae7121ba5d0d14f72b9c48c1974374894bc94b60bc1a644,0x3670d327869ce297834e70cbc1a69de573e50b52b95f84c93979c26]
set_option maxHeartbeats 0 in
theorem s13l5_38:s13L5 s13d5_38:=s13g5 (s13h 196 769 [0xf9ed4a8a90a09bfcf4b945b225a38fc5571b7ca2854a872084967a77df54eea4100304b51ab7e0366775760d98e09300c411a27ec4188468e71542e50dd42884,0xda81ade4881280d1b8c7226f154282d6f2e218340a4894b37f237a5e346883b2316ab59a8a77ea6f6684dac1141a226fdbd301c8956feab236f4b47eba1412f1,0xba064a36491680db3d96ca9bced]) (by decide+kernel)
def s13d5_39:=s13s 56 [0xe0dd9c92f06eb4d97538c2d4babd760bc1ba6fa5e37d0b52f2f4d82f06ea0797903c2d4bc306d324f1839c72f6c09926ec0992784cb4b93c2646049e1a64364f,0xe15335a23819c6b442a64f453a25e2b3704f2b39cf2f08d8e193e73470cbc8828c70cce1461165a441466fe6e37f1c32f0fa9bf97828cf84bdb1a5c9e1bb3965,0xcba12a27a3ba7a0952d513d3d16a89e978b444f4bd98d7e61bb313893e76c25eccc4dd9989fb09c49fb0b1531bb605f97bf4e99689c45e893c49e8bf26f9b914,0x330a9974b46716c257334f9e4257316a9e7316a97671c58a99e6734e96ce2c54]
set_option maxHeartbeats 0 in
theorem s13l5_39:s13L5 s13d5_39:=s13g5 (s13h 143 786 [0xc46187730c64bb7e1a836f045da12419442020aa3be02083404821920400d09023036c8b4069bf94e060d04e472272345659bf06d7dc808dce319c6c4d9ddd03,0x17655d86b8dbc5d8bb05d88b41a3203389b4c38c5a323738c45a9b9964b0c297ce7b]) (by decide+kernel)
def s13d5_40:=s13s 15 [0x4e9d72d4e1c1254e4a72d4e2d52d84a8a996dc1ac93cd64774b6e104c9e5a28265b4fd1dd2f168a7e97b32f697b34ea97a7661533c9c0cecc79]
set_option maxHeartbeats 0 in
theorem s13l5_40:s13L5 s13d5_40:=s13g5 (s13h 48 796 [0x67e021ffa590c3a8501c2006438ceebb1bbf82ec40b3f41b20d5dde236cb2bbee7105]) (by decide+kernel)
def s13_d_5:=(((((s13d5_0++s13d5_1)++(s13d5_2++(s13d5_3++s13d5_4)))++((s13d5_5++s13d5_6)++(s13d5_7++(s13d5_8++s13d5_9))))++(((s13d5_10++s13d5_11)++(s13d5_12++(s13d5_13++s13d5_14)))++((s13d5_15++s13d5_16)++(s13d5_17++(s13d5_18++s13d5_19)))))++((((s13d5_20++s13d5_21)++(s13d5_22++(s13d5_23++s13d5_24)))++((s13d5_25++s13d5_26)++(s13d5_27++(s13d5_28++s13d5_29))))++(((s13d5_30++s13d5_31)++(s13d5_32++(s13d5_33++s13d5_34)))++((s13d5_35++(s13d5_36++s13d5_37))++(s13d5_38++(s13d5_39++s13d5_40))))))
theorem s13_l_5:s13L5 s13_d_5:=(LA (LA (LA (LA (LA s13l5_0 s13l5_1) (LA s13l5_2 (LA s13l5_3 s13l5_4))) (LA (LA s13l5_5 s13l5_6) (LA s13l5_7 (LA s13l5_8 s13l5_9)))) (LA (LA (LA s13l5_10 s13l5_11) (LA s13l5_12 (LA s13l5_13 s13l5_14))) (LA (LA s13l5_15 s13l5_16) (LA s13l5_17 (LA s13l5_18 s13l5_19))))) (LA (LA (LA (LA s13l5_20 s13l5_21) (LA s13l5_22 (LA s13l5_23 s13l5_24))) (LA (LA s13l5_25 s13l5_26) (LA s13l5_27 (LA s13l5_28 s13l5_29)))) (LA (LA (LA s13l5_30 s13l5_31) (LA s13l5_32 (LA s13l5_33 s13l5_34))) (LA (LA s13l5_35 (LA s13l5_36 s13l5_37)) (LA s13l5_38 (LA s13l5_39 s13l5_40))))))
def s13_x_5:=toC256 s13_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13_n_5:2255=s13_d_5.length:=by decide+kernel
abbrev s13L6:=LevelN true s13_T 6
theorem s13g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 5 43 43 2255 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16 s13_t.perms s13_x_5 Wp hs=true):s13L6 Wp:=levelStep_fast (nl:=2255) (nx:=s13_x_5) hs s13_cfg s13_l_5 s13_n_5 rfl h
def s13d6_0:=s13s 56 [0xf2f88f83353178336617a2066979106697833431cbc19b70bc25619a5e6819a5e0cd245e0cda85ef819a5e3419a5e4b51f2f78f93fd3179127f97a7647c9663e,0x3f023d50fc6811e3f023c10e7e0478484fc22608f1f81383c7e0479e1f810549e3f023c20f878c263f223c60fc68f183d2c3c5e1173c5e417245ef882e5e9db1,0xe146e6c00f1b801e546e007a61ba2003c6e007ae1b801e406c3c28bcd8f179a1e107e347841f868cf083f023c98fc08f4c3f440478fc8811e3f023d70fcd011e,0x1ea86e3400f1b801]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_0:s13L6 s13d6_0:=s13g6 (s13h 586 46 [0x9589dcc98f06c411f8d960363c468ad05760d95e7794206d27c19d445b647881b14e67922125b627704b5c88ee5624034101120fa423ba9d91f1685067254850,0xea2a89f0115440d04abc1b414109b3df19c6eb9092b121a92d92907d0dc505b411362179dc41a5b7efec943621076090a8f82c38d8210363be4b78cc070646fa,0xa8fc127d15a34467803507cec0642f2e3f2494aca81a2f788c9791f3b1149f2fd15a959e81101c4df52b10f93405b2b0660c7c1685aa140399e20b6e60940733,0x60890e37acdfe48706440f2e765e353b03c4b88e7bfb198f98fc4a0cce6780e67ce1650fc7c9ef2bec2f2edb1f11587c7b17bc42828f822bb77c999345730a29,0x212081b9289f01c0f0b2dd519f380d1690e0882d80decbc403db01b2439efeca222508ec536c77e3c2f0ad8881bf65e841bfa11d9ef6d14426f7514db1df047,36]) (by decide+kernel)
def s13d6_1:=s13s 56 [0xac178344f178f04c978f124c7e447891f8f12b87a3c4aa1eb71e2f1e1872708c9e277c3478f47ba178324f20370719e406e3c9901b911e406e0c93c5e0e33c5e,0x9df1f0678f836c33cbd3ba1b65e6571f4e3c5a0953c5acc78bc7934c376c3c5efc78bd1111e371e1812f223d70dc2aa78bc21678bc14678bc78884bc4f678bc7,0x8524ac08524bd3ca3e9e31f4f08f836d3179106d97836ee1684ac36cb41b750b5f036cb41b6809c0036c9c0036cbc1b620bc0836cbc1b660b5c036cb4be63e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_1:s13L6 s13d6_1:=s13g6 (s13h 617 70 [0x3164478da1027ea364bb51b8764fb50063c360829a8236233d0201c6c8f881e3685022040f8d46c483e0256145047ea3614413611f1b8080e07a6c03e37a884,0xd1158b602bed7fe6cbf880e0880cf8013377580cdaa21b5da0197009b84ac121d6f11b0ec3fd410064d1e0266111f81f6d5788baf0adc7d470408f4870063c08,0xf84b4ec6710226ce47fb040a2a823e353ba8dfbf8b602de3df802862b1b8088e365bf80356014b158dea210f7f4d880a38401a34780a1840ef88e5b671158218,0x37e457ea76b3f8f01533b5ba9dc3406ec088f044201e5ea07c8fed036806ec036e01b3080db80048cd97c7c141789b87fa23c6c0f880a3de26e03661b03fed,0xff506a47f01416203fe115859c01fb00fba70b4807cc255007bc807ac03ce0078d1e9fd3fe3fc63f800e78280e58afa23d0b7c071c17c070c24084080e22be02,0x8808bc56011580401ef4e011380223010f9010d8403d60a0b3fc0705004268f289003ce3b11c01e310e0107812ea0a1141020b11e03fe4fe9fe17c081c8080d1,0x1238024302638350a84008fc23710141c10a040e108ec154023b2008dc84c7114080c1753b33fe70b023315d4102275401f347]) (by decide+kernel)
def s13d6_2:=s13s 56 [0x9f8138747e04e9e1f81054ba3f3a3098fc89d183f1a7460f4b1d178e35013801c693811c69797d47d3ce3e682925e342925e149404e002924e002925e1491056,0xf9d0c3938465d13a7a47ceba178645013803aa86e3401d1b803a146e6c01d1b803a546e00ea61ba200746e00eae1b803a406c7428bcd013a3f1a04e8fc09d043,0x603612f5a1f60b45e9ce8b412ae8b599d17a7e47db1d17a7dc7df9d17a7d47d3e63e0a3745e9f11f4f78f9d582f3a0992f4f68fb73a2f4f58]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_2:s13L6 s13d6_2:=s13g6 (s13h 440 146 [0xd0200d103519bd8a0bc76f602057a204910257a2d13b040c8a2bd05a058bb11c409304a0399e83881a67c280e0925886fa8e0e0e0a9482ea1671084202ce0d41,0x694bc696e8f622e5e8b29201e8bfbea204296e9d888919c2dd44962a85a85a428bd542d445fde21de14b3b9ccff458aa16a1616a67c4845fa5e0944849244284,0x841ef02c6cc70a03886a18ea8e20b4d2c6c929a133859c4a461b50b23c295f01a022385bac385fa238203529aa388cf88e18e8092082c89f11c4166a233ea201,0x24df503d925f35d99ce739cc2f9332caac666abdbf399350dfb2b91bf30a058dd41012ce0a2dd3b1a83510841781636638]) (by decide+kernel)
def s13d6_3:=s13s 56 [0xb45ec098bd82617a2602f22c05ec170bcd3017b0542f1ac05ec0809d8101780602700c05ec020bc0b017b00d79738602e4fd8fb025b9783647d80364bc5523e,0x17a9102f0220560440bc406bcbc40c17b1102f70205e1511f0a8902f103632f156902f07b8f8807b97829481788122f7c205e0831f041902f1026b2f17f902f1,0x1a102f10a8562150bc688158d102f101c92f10404e2080bc71e40bc0081380102f10a05e2020ac404]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_3:s13L6 s13d6_3:=s13g6 (s13h 925 194 [0x7605fe4fb9aff53d33f30911a4c93b1024e99f46e352f503d88d2fa5ecc9a81ee670da85f11c2ce7147668ec26aa252a62a5568b5241da83aa6ab3b09cc9285f,0xa764939ced1b39329d9c9a0ea6eabeb2e92226a114d25095758f495d933877a0c3a1345753b98828b7a838bbb388ad8717f41874995fe63b2495fe05ba0b7b34,0xf40a0bf34579b3bb7adf398de4f64aa85f91de4964f751132414a6f837cce732fcce6abe9f6a7416f07b55f26a537a34b7414f46bd79d0955249877263ac7ae3,0xa4b22914cc491bc66961fea3eaceb7ea412bba8a5be6bea4895f04ded3a5cb263e657d7603931049540c93309ce6298924946f895e22de5fe9debd99cd4f658d,0x73869bea91be75f83928127529525ccd1dc5259105e4251ddbd0162484887667a0dbadf23b524b91bd8763f444a3b11c40ca924a6b4137c4ecd04ba94a92e660,0x6aceb0eb4ec1ec5e95f7fb83bbbb50bf39ce64d20bec9278f5df22fe8cf5675572bb2fade05f9c98cc9457c96f2f325d4bd2bd765cc911af0adbcb92593d92a6,0x6fee6103b4fbc7a3793d92350be7709254d0aaf6a9bc48b1d445a24463cbe73a77a1311ae9bed46f364681417c6623e76404b6fb7ce73536f3326685fe5bf0d9,0xee8490d0319623b992de07f32ea291be64e673a83aa3aeba4e64cd761fbb61a57c3a57900322861e2328473ee7325033075a67b3244944884ded1e83cfa720c9,0x6770a6197a30961aa85badba4fedee9281a84d0d0b1ce259fee649325bea215f536ec9e8809519403141865b8c0b33e7ba7fb39ce21de6ba6fa33ee3eeaef6ef,0x29931e935ec0ecbbced57c42746868cb775f4941a6f0bf1c8126348b75143bafb51bd0d1d4902ddbdd9258]) (by decide+kernel)
def s13d6_4:=s13s 56 [0x69a89da8917be6a2f6a404e01a89daa817b5082f52d45e05a8bda8c17b16a2f1578f883c7c41317884c2b10985e8840ad1081791102f100c72f10b85e12b205e,0x3942b123942f143098fc88a183f1a2860f4b0a17845ca17b1144c7e4588a1f8a1b293837ca138a1f897832ca17b114b87ac452a1e92f47da9313a26a276ab84e,0x44c1143f027050fc51e168114787a0451e1f99142d320450f4082a4a1f8114107c045041f815a2f16394271f9942707c942b07c942f12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_4:s13L6 s13d6_4:=s13g6 (s13h 658 460 [0x58f4ec961a2f46de650c05a206531ebce96bbd8468c137a2a3912108e5ae80e17d8528d151d8e31e923bd3a468c9518530d16196092257c96f265d4191bc2cd4,0xd490a82c9a1a8520d0506f064c92e4ee1649992a614042f74eea37a323250450c2508cba430cb7197e33146660e4ef51975f74bb9dfdd1bca81a2e3112276772,0x9de9ee966165fa5b0c1042f85a924d4137d4a86370a817f7785f0a210415221080d428ce730512a4a1352258d34a91d643a8f8e4149667114e34510849681bf1,0x507447d6ff2549dca84b25347da5f0d3418ad40843a7fa5f8d351cc921ab9b350a4c41983afa450486a2055414144282d634ba1a60390a038adc689248098e95,0xbb0d9424a4168a2d0cf1bb4ac198e15a3ec2b8750b4182229351a8d53d2bc6580cb51ccec913f4ae180e4ce3be4815a32b860899c4f92a4295a376863448f4f7,0x363d55cc4f519ec3902a8738558ea4ce22ac6560cafcd49115f02ac62b3a4d10fa9064d21a05a14b23e15632b062065a4c12a9e95632b066780e22b02b4628aa,0xd62197e99e928bfae445c0cb74ae738bd4d06cd9cea17e4d85d2c465f8d81194e885fc9623f682a617031735bc12e616e35506deba8e672d9ce735c468d95a47,0x145a12ec94ba5f8cf74197691ecc4b45e8ce77ba9d944fa25f97a33306b30cac9f36491939b6d95d2e46640]) (by decide+kernel)
def s13d6_5:=s13s 56 [0x459250b53fa3e045131f8114987e8808a1f9102287e0452e1f9a02287e0452a1f8d02287e045101b8114407e0008a1b8002287ea408a1f01140873f02282427e,0x294261fa214a07e445281f846ca138d9ca138adc7cd0a083f1a2820fc5042037002820dc00a083f14a020f83465041f85147c28a20bc50fd49c492509c50244b,0x52a1b8d00286e005051b9b00286e005151a8014546e08f0050d4003649c00a4c37440050dc00a5c37002880d800a203714145e6c50bc51516823ca168a504c7e,0x50fdcbc97250bd3fe3e00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_5:s13L6 s13d6_5:=s13g6 (s13h 632 578 [0xa3346ce8f9b21d929fb332691e93ea49d1494c819b432ff965c69bb38d9a0aa116cf4c51ae435f86ca8c9eb4145d16f34b76c74c41a3ef64caf4c31a2ea99259,0x40da3185a9c28bba748d1f18d20c4766de9ae3694733268ae61453597a678c59d188e11b3c32b55d10710c59f188137d0b3406718da01b0ecd4b7b925da0962e,0x85d77925946f8847bbeb6f2fcb7c9050df06d06de48fba26d0c473b36c63c3aac0ea1b832c29dcb0ac7bc7a760da71933ed7f4ea1b4a3483a1426762eec9b3a7,0xece7185a8740e730a17e7ff4e41a28323b43a06210d0e41d49682126766616710ce61ca91d14955b2d919f1d37c6d18c40a851a0389ba08700c421b524249262,0x4a7b9a82082fe5888238e90e3240e71847b503eea7612ea71d21c6740da9195d4ece91910328cd99ee9d2310ad9522ec5b288419ce331dec36c969d0d016a1b4,0xd831b11a0ef51d8488503a434903ac6760c6c06df0fb042b6a1da34df8fb988ac3b3b0616a08ffa91a5f61da3aff437c32cc2426ccaf63f4e919d430ad58e554,0xc6e34baafb43a0d90b99e433cc615bd1d37b53d53bb20798dbd1d354c910f752b99c4480e1de34cdee622b21c3b8677341d8dd53370c7256590cb31963c0eb19,0x780ea4820780c0f218d43c862387a0cf5190e84820b222b11c10b2798cf4199e7356768f49aada69be9ea33d8615c11aa8c3a91367b91a85]) (by decide+kernel)
def s13d6_6:=s13s 56 [0x51f142550f5b8a178a0c3938464a13a80c7df0d143d14e85e1f7285e3f9285ea011f06494406e0e32880dc3e2809c5132037222880dc19250bc1c650bc3e23e,0xe2b51f7e285e34b1f444450dc50604bd4123e4452e1b8554a17842ca17828ca178a1109789eca17a81c7c52c178344a178a04c978a124c7e445091f8a12b87aa,0x5058f87153178716617a20e297910e2978716e179a0e2978716a178d0e297b80e2971a847c7f63e9c50b412a50b598a1788f47c5134c376c285]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_6:s13L6 s13d6_6:=s13g6 (s13h 595 441 [0xc760c2aac144e03506aa04ab840aa708ec2a7c088e77dba1aa30b0b382145e0245c2141a26b0e7102051584ec094f03fb80aa3009ae302a7c144e4168252d214,0xb188045b807170389aa233c4202838781c2c0e060ab700559801c1c21d838184095f09d837b8348608517827412ae095b0557aa1a630428ac155610204a981bd,0x2b1d1e12ce447e0ffe100ac30222061500803fd8c70b457c0706710430e3e7115f02aed502a5c88f01c40e3e071b15855f8089188e76450cb0a57ea055d84808,0xc0101640e8e2b0ad34e039f80701cdc08039d8414670a7613c6096f039781cac680c0acf2096721a8815d885658096b0403915f0072709a239cec0200c81c8c8,0x650c470cb18820140571bb101c5d8106eebd0cd18215b60428dc04c18425dc57c4ce180e2028cc215be025fc105e080f22be02678c02b6d5025ec9056ba3c25d,0x2bec057b828fc04ff8b098f1d988302b9c049d84049d81a815e6081303a981d3c630cc7199030aef01476027ed1e130e3b990302bac20ae704fb8ec1d2c1d3a2,0xe075f11e5f8cc018583bb40561920aa720a074784c98214c107e47711803ec3086058180aff057b80aeb0815fe09cb05018243c21396ed141d6c0eae30c6620c,0x211145212123e0243880b43bf50a0587a3d548fea2a8aa213e638aa6780e14ac2c2c5852ba9d814161099b040d81d8c5f0ea77b3a1606095702012ae53822102,0x9c104338162e1121007c50aa168405e200b1300fbea]) (by decide+kernel)
def s13d6_7:=s13s 56 [0x5e311b84e686224e311404e006224e046225e6031f3008f9a0d99786cea158d0d9958d0d99786cd013800d993800d99786cc415810d995810d997a83c7d41a3e,0x6a12700ed30dd100763700ed70dc03b203676145ea111f3405d8fc681763f02ec10e7e04e3b1f8176787e04153d8fc08fecbdd8c263f22ec60fc6bb183d2cec,0x1b3b17a8547dfbb17a84c7c147d8bddac17bb04c97bb12a872ddd8bdd861c9c233d89ddba179a8d0139a8c7c03b54371a01d8dc03b0a373601d8dc03b2a370]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_7:s13L6 s13d6_7:=s13g6 (s13h 396 710 [0x7e204910352491495822d4638c1032220b42898e39c409304a0399e78e0349a140704910924870407f1c152905d42a108421016706a092482638350a90291010,0x3bf7944449412ed1258aa1407275a140b48517aa85a88b8851de22d7bcb388b1542d42ceea2104ecbc1289093504244284d0200d10350b6d168942fc69340441,0x80b0f77de128388487105b689ee925b42670b38948cb54701a03a3825b407f1c124105913e23882cd4467d44162d044ba76251172f4594900f45fdf50a08ef01,0x210840585e12638840]) (by decide+kernel)
def s13d6_8:=s13s 56 [0x11978111197a8847d43e3e6071f340b12f1a0b12f058a027000b127000b12f058d02e020b12e020b12f50e8f8ae47d4363ea191f4eec5a095ec5acdd8bd42e3e,0x2f5118f849e6139109393849c31c9c25624e4e127245e127404e0024e4e127a05e0424e5e127305ec424e5e23f1f1098f888c9168d11196888d0138011193801,0x82a4b1f8b1cb138fccb1383e4b1583e4b17891cb15a89c7c58c263f222c60fc68b183d2c2c5ea251f622c98fc8b1163f163652706f962706596]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_8:s13L6 s13d6_8:=s13g6 (s13h 399 740 [0xd80e09750b238223850190b90a56438854710b0e09b54aed17599f01c550a02035249125470404070a9048362128af98e1404ff6a0d42a00f17f4761f148d410,0xaaa3621692088ae1bade694407105a886e35250552029dbad2b109048444a4478372150328144788d6e6688f199dcafc93342a4adb119c0689b5072549620959,0x6214bb4502da9d8a04426c198256699e0208b1ea50b60915d159a2a3db80e2ec0a095da560351b148aa850daad6ddbad1a8da3b9410a142390d21c101c6cb420,0x121cea04426c14e3738dce29c1016847b]) (by decide+kernel)
def s13d6_9:=s13s 56 [0xb203716145e11b2c4e3672c4e005841b8b1fa938924b138b048968b24b1690647cd01163f1a0458fc08b2037000458dc001163f022c10e7e04e0b1f8116787e,0xc3938464b13a8b47c5ba1787dcb17a8ac7c97e809c97e3ea291f002d50dc6801637002c28dcd801637002ca8dc00ae49c00b4c37440058dc00b5c37002c80d80,0x341365e041365c15f1f3068fa7162d04a962d662c5ea351f6c2c5efc58bd4663ea311f051962f3048fa8bc7c5ac178b04c97b7162f3058f8b0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_9:s13L6 s13d6_9:=s13g6 (s13h 522 745 [0xc441430ecab100e20408108e200c3708510619830bc842060b84084c706a2a818560c27035c308c509a183e2b0c1b542817f604073b010306c17ee3b1417f281,0x42cac313c18960bc705e18a6389b00c3b23b04ac526c4308c20a05f738338188e100817edbd4423886e080621853818360bff54ec44110a222b3b04038187e02,0xac502eec8cf0315c187e0c2b006318ae142edd218a6ec77b6187648b5886339546c4308c184ea8aa140bec10318c245c07b0317c2018b66c0315c20c1f018a60,0x16c5d8144063f90619840863d80c7728e086378071b111c408c70305c8436233c470406a0d46e2018864018861546e208070b00c77020a18e6031bc201c16c31,0x6353b10415c440440723fb10d4ec1b0c3b08418764088601a70b6e1846aed8a0308c20220391edc2d46c607040311c2a8dc4154476186e0405b11c0c8320c332,0x47880cab0842cf00cbf065d832dc19660caf06558329c586518327c19360c970649ab0c8f0806458b2b477028190e11dcac053]) (by decide+kernel)
def s13d6_10:=s13s 56 [0x41781052978294c17921c7c90a3ef814a5e1b11f0528d897826d317826e617a204d979104d97826c31cbc13770bc2561365e681365e09b245e09ba85ef81365e,0x7a487225e125984e4424a4e125245e125404e0024a4e0424a5e125305e6131f3088f82953179105297829491682949178d052968295013800529380052978294,0x243f0248f0fc0920729f99242f320490fc082a521f92184c7e4490c1f9212307a3490c1e855d2183f2c485e5890c1f845d2183f240e52f1268f8934c17b82424,0x49021cfc09c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_10:s13L6 s13d6_10:=s13g6 (s13h 749 811 [0x759de585619ce1be70a19c60cdf019b68f090cd705511f85cb0334d1e4c96894d04280a1be15e19a6108b4810199e10813e06658331c58210330c1353df1b6f0,0x2c5f0d075601a0605fb1ce08c7c603ac06a067f8b819f61033dc21b807c4418d101686f81780e1700cf354f79db78b8e16a47c06725471080b033bc0efce5506,0xbfc78699834bc3f4312b2fc60331c1034dd1e82ba82b081961a66a859c2a8fcb0d2f1dc34ac069384abe09779c0d23068f80d1b020d172ad006898b94343c834,0xc06b5919f7e46095d40d671670358c025606afa3c0d5b02039d95850355c3bea088df2b458081aa6779589d51b7881a9e0d4b086a385585940350c1a7e10d3b0,0x8868f82c0d8320d7f06b1906ab80d4f06a586f0346c1a0639a1b0e012bc131c4842be1af659f1e1a8e2b0d1701b06101fd4ac0d7f020d7b2ad01aee0d731435b,0x86dd841506db906d1836cc20697ab010daf06d58436241b4eae1b46ac286cf80d9b0806cb82c364c5620a0a03e500d23020363c01b1642c430487120b0b1f05d,0xf8375c06e9840dcf379598e7344711dea63441b960141b5e8f8d428d40dc301b760dab05eb46b86e3ab0da315fd1d44204ac0dc3572e06df8467c366c06c9ab2,0x3bccf044f86f180ddb06cfaa06e9837cc1bde04a841b4e00d3767890e786e7833d47b786d1abd1519e23ba0deb20de73bc4378c56905d14377c1ddbeb0ddb06c,0xf2faae215080e0f070580db321b00d3f1efa0e07080dff07018434ed4d037fc1bf6b68810df303788d8837dc1b5e11037bc15006f5906d5abc10480379cde210,0x66f621c3e41781b6e76f6021c361ff0350d0d43ef823ff2d41c26c]) (by decide+kernel)
def s13d6_11:=s13s 56 [0x70015f27004930dd1002437004970dc2560121b8024247e009101b120a2f047a42f242420ec49690bc0920639f9a02487e049091d8124247ef80921d8d02487e,0xf040a42f242550e5b9217920c393846521389f521792742f242480dca02809ca023e009091b8024a86ef80121b8d00486e009051b9b00486e009151b823c0243,0x21912f51d8f8da47d4723ea371f4e485a095485a095485ecc90bdb1217bf242f30b8f828d217986c7c7fa90bcc323e4960ac92c1783452159204c9786d52123]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_11:s13L6 s13d6_11:=s13g6 (s13h 687 810 [0x2438aa3aa300d53024d4408717838ac828707a7fc388c834bc32082e1c3655c36ec06a7899caf0bf5d06a5a44384c0d797c427c24141bf648382cb3d06a38190,0x50a1c9e045381c9604500e3f574ef0dc35786b1b5a020723ab1072185d886c295820e3f006df906af8bc12828ee21c7602a101c6e01c0e3301ab69c0d57021be,0x5039ed5d3beaa1439dc021ce60e6f08e07358035ad50a1cce0e63072f8396c072b8467c394c06c9ab2aaeda58d145e350a67c04f785ae7636bde5a9512969df5,0x1cbe12ba42839bc143a5c01af6119e1cb603a4c1d1e4570e7f09761aee10e571477972fae5cf874581de170e8703506a76835cdef28874181039fc2361ade42,0xf5381b06a880fc8710812b04422b03aad5c3a4c1d0e0e830835fc8399c843acc20a1d5e55e8cf8755ab8841cc6101d4e127d050ea34e20e9f074daa143a3c53a,0x4e280861b0e05d87598391c1c2605150206e390df2be703aad21000c3aec1d7e03aec20ea700ce844a7ea2243adc05480d2748ce20a039221b0407106fd8101c,0x5042102221df06877180e4f20901c45624480340392c8240b2076f8df876d8ee1dae0514df87158640ed329ff3b876780a0a670a21131fa41d9653fe1d8e0ec3,0xb1077f86fce077d83bdc63850520510779a44c71701a0d8f0338543bc40d8b487c6e1dde10421035c372c36178df0eeb020ae2050d93ef3b0ee700a0b41c5ea8,0x7838c70406a07818]) (by decide+kernel)
def s13d6_12:=s13s 56 [0x1f0d086097940c304bc3be18e5a683be5a1df245a343be5a1df404e003be4e003be5e043be5ea3d1f3108f987c7c3223925c003224c003225c003224e003225e,0xc8b13e3f06fbe27065be2f3528f8305315910609583049158304917be060958304724bc182809c003049c00304bc18340bc08304bc18260bd88304bc6063e1a1,0x9f1b80027c7e04f821cfc09c3e3f027cf0fc082a5f1f811b4978b1df1383e5f1583e5f17891df15a9047cf8c263f227c60fc69f183d2c7c5ea3f1f627c98f,0x13e406e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_12:s13L6 s13d6_12:=s13g6 (s13h 402 960 [0xfa8e146a0ce0793843c5c8381e4e41e462d083c7c16a140704ba95d0e080d40f1f08078d82c3c5c561e2633e0883c3c595c71086a4a0f0b165149588e8b2b01c,0x401ede407b580f672107b1803d7c07a780f5b07ab905a0f5307a78ee1e9614e1703d1c07a183cfc1e761079b83cccef2f1adbdbe203883cbc28c703cad511686,0x59f0407c180507a38cfce2107b98507bf854e07ab83c7c07a183cbc85b503dec502a402351083cfc562381e7603ddd511dc6a07b9840907a983cdc1e661088e2,0x82107d18440f9b009672aaa07cf83e6c094cf0f6f007cb88704a1f264aa240a424500f6714129587b1803e3c4381f16a8a70a84711dc0703d6d511dc0f8720e2,0x704071540fbf07dd81ae27943dcc0d2b1687d783edd50a56203850103edc14505fa040fb308100faf081200fab07d383cdc1e661f1c0f9f37]) (by decide+kernel)
def s13d6_13:=s13s 56 [0x9a9c7cfba1787ddf17803ea86e3401f1b803e146e6c01f1b803e546e7c28bc236f89d4863e00f841b93047c492f89cf8244b4592f8b48363e6809f1f8d027c7e,0xf05e3531f0b18fbc0b1978585317910b0978584917be0b097800b093000b097090c7cc4e3e9cf8b412af8b599f179f582f3e0992f5228fb73e2f3128f8465f13,0xf098bc8bc17bc063969a782d78245af048bdf3c178d782d78404e01e09c03c17bc082f02f05ef060bc1da3ef01da5e3ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_13:s13L6 s13d6_13:=s13g6 (s13h 663 1004 [0x2a85c44f99c0fe34e1650407efa70a0907ed9007eb807267044110a217da562381fa602cac5153c0fcf080fcf0d46f80e29c46381f9610a20fc707e190848810,0x41ffe41f8e21c0ffb0231c0ff30d46c0739a8c70db03826381ff604143fdc01fe611c4143fbc09baa3a0381fa6900fdf15fda9baafab3a51174f11287f580fe7,0x160486c2bc10235442036a9ef8d88203e101b0202e10130d88078b5ce15ba95b6220160100715821a8501cd6a0119c119c2ca8407e582c48400c83f1c59c282,0xd60419c20c60417c08416c84044a20ae105308278412c208e1043081fab0103b0081b840cc24205e8f102b573850671b0409c286e01f161c28dc06a2101f5442,0x716510a30bfd7e3c427c2136af1043084b810424c211e108b2041037578d7c10870205614210606a0820fe041ec083bbdf2be022066041ccb3e3c41bc772be20,0x436c221ae17f8f2fa10b308578422c20ee106f56208610d308158433c219601c10ab008218e8f415ce17457c4810c30217e10bb0216e110b30857842ad5e810a,0x2217e1093083f841cc5614470443c020822168f0441c038842ec561411030338216e108f020821fe12b010fb087b8410f30877843ac21ce110e30ab0b28086f8,0xc21ce55f8f0417c20764201601133228257835115f04841112f240257c042be224659f1e21c62b105b02256010c354ac1127021123214088f8446c2222e0444c,0xa03e501067020450c0227e4089d9088e242147ea144418c20b421e60b5044dc1547e588778ac2c112b21127088784440c843a]) (by decide+kernel)
def s13d6_14:=s13s 56 [0x5c60fcb1717962e307e1175c60fcb8394bc60a3e305305ee0b891e971c8978595315910b29585949178595013800b293800b297810b2978594c1798ac7d48e3e,0x71f812e247604b891fbe025c76340971f812e0873f0270b8fc0973c3f025c1ca7e64b8bcc812e3f020a95c7e044865e5c6131f912e307e5c48c1e8d2e307a157,0xcbba179712406e00b891b802ea86ef80171b8d005c6e00b851b9b005c6e00b951b823c02e37005c48fcb8517823d7179712107624b5c5ea491f025c18e7e6809,0x9f571798bc7cb8af49]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_14:s13L6 s13d6_14:=s13g6 (s13h 699 1105 [0xa21b1b42a70a9b4202d11acd9c6c4a6b76a1103682b44a054a1b91133405e74ad21b96511c43605050d6032091b645df4ac6407129535b71f2de4066a2ae71b1,0xb6220b428a4dc23daf1544335b10ef59e2025713e9b49b992325408b9a37963dcf9486d21cf36826f3c1469adaf45467886f2d892deb9c94da995ce26c2d744a,0xdc1dadb02f34b2f942ff680c8b61f5b1f7c19bbf5b5f9f286410a81268ef53707dd3df19102d97bd86fbea6322da7bd1988926b9b625f55cb6e88851688d8214,0x49a884d8ffa103a080e2126e107a08812b12a513adc05565f9ae165b3185d1adb8134af0fa736bea575d3bd2f6be275b15b9e081913f539a320d7b6a4cd1087,0xd2246251172f432591de8baa899b20a2f4871fbca32224a113ad8824d74efaa850198480e2ce92103a0408c2d7a907ad88093596526e90a074bc12822371902a,0xda0a339e286c129fda886c072bf3527dd28742486819105955e896f5c1b55049041644fcd442a750b27be114304aeef14b6a16611bbcba0de7d445746d469d8f,0xa882ce21b83392d1546e28029d5cf741b0a77a8aba0]) (by decide+kernel)
def s13d6_15:=s13s 56 [0x4417c105497fa0fcc262fa2305f3460b6b07fc127cbd3971682557168255717b32e2f2eb05e5c1325e1b55c48fc102b8bc8023e401245edcb8bcc623e1195c4e,0x4dbf817f80db97c68f8083d9a05c0f7c021cbee3817c170787b05c041f69347a4a220be08944be61a3f0991f9c8a62fa23912f806a927ee1fd258bc005493c2a,0x701812ff02498f68b8123d9a01c0d60380a3780e036e6f6c0381bc038e06f01c151ac0704c6f440381bf80a2fb6e05f35c041ec070106d01c041f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_15:s13L6 s13d6_15:=s13g6 (s13h 428 1032 [0x144d91fa424e6423fea8226649b126709098478c0a2a04117321b95f38aa21125f091e23ee1457c424de6e22be26c471092d84f80ce360929841b02a40897a44,0x1e21ccfede08425161104a0c03dce5519fc4a0c0940733fc70a20d814424fe9111c426d08a18111c2a1de2089f83e37127b0882889018044dc81277211ff26ea,0x951aa20a90953abf481012ab0953aa24254655ff73850484a7cabfa8dea20ad90e094b85153c427c04a5c08c710949a703c1454f551678252606a0947840825,0xf6238258e01c151fd8961a704b0c257e12bb095b84a4c0d44255e109498ac4acc0958571a82a3fb8fec8704abc6385ec070557550517b105fa8f6f04aad1e251,0x30e095f84b6d5cbd98e17b012cf10e095d84b7d50517b12df096b850965abaa828bd895b812db096b88711d89698070bd8259e11c12cb09638070517b12b3572,0x4b2d1fae5ed8715412c35412e3]) (by decide+kernel)
def s13d6_16:=s13s 56 [0x9e19770be2ab88be21788bec723f4589a1bc32da17f1582f868e22fb1b8fc37ea13c32ea17c6747e1be689e19668bf4a23f095e098f79b817e93d317d1704c6f,0x7e0df30f27a0186f93c37e9549c1bf309f1037c9e61e3f0cb4c5f0cb985f881965f441965f0cb63f2f865b1e97d8ec32cbe19698e5f0cba532f22c570de1bf70,0x3f984c7e444fe60fc689fcc1e9613f97867c7e33e98bf8a716f14e4c7bc412a98f7887e531fb126986f6411fe21e12da648ff17e2ec44588de8b12637a2c480e,0x5838e5e1171c72f1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_16:s13L6 s13d6_16:=s13g6 (s13h 516 1203 [0x8587b40977aa213072104c0c225fe04bec25d825ee1025e6425de11c4144bac213e0aa9195b0e5543a8828973807119f511588e47f60393382a3fb11b01c8fec,0x288b52a71899384c6c261e131f22b132b0264e04130f0937013232131f0898d849bd5034262e04c4c84c3c238284c1c84bdcbb4504c2c25fe12ef09819158909,0xac5d884cec561f12d69372828fa4dc4cfc5ed09a18ac4cfc5b78f899d8aca84cdd5a4dc13371797bac6fd89998aeb9537a986262e132f29c483b04cac2646a88,0x126e4625944d3c265e01c11134f091788f65134f09a784044073bf7809a58b5d1dd50a2f0416a09a38a08351b5ef1347099782f9c113472a823d942b7f789a18,0x4005982a136f216c137136b21367026c61367251f1546d178267601c6c4efc4d7c80f82a8daf7a135b0570f7ce26c4d8c09afadfd7289ad93712f609ab909a98,0x2501ccf136b09ab863e27060137f021377233c6d90c04ded518c3e1446e26ae137709b984dbc1f135305457134302121b167e1444d4c26eecfc536097b137321,0x13af09d581ec4e9c2746139f19e373b04e6d3884e5c56027266f138b0b704089c7ab409c3829637a8908271613870]) (by decide+kernel)
def s13d6_17:=s13s 56 [0xfd2c982f88b984c771174460ee22e68c1ec45e95cc1f845c55cbe22eb0be1ca98be1cb30bf10394be88394be38e6131f910e3983f1a1c7307a2bf305e2c1305e,0xb0417d6022bac045f59d0beb02a4beb1014bcb1334bcb0c263ba25860ee43660be99e60beb0d183dac405307e157585f36d585fa5d1788b802788b822b98a5b2,0xdb511837b558fd6262bac4c5f5930bf11617d12c2ba2585f584365f58c9e5f351585f5899e5f5970beb1a17d6542fac345f58809eb1017d60027ac005f5820ae,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_17:s13L6 s13d6_17:=s13g6 (s13h 492 1252 [0x95e823743b04efc275e6f16c4f3c76279613b321b89d5a7b13c75413bb086f13c336277e9c42766451204e9d29036277613b709d9976dc4e8c273e2446bc2b6f,0x4f9c089f78289f584fce0827ce31c1ec6a44e8a9cec73fb7889f188dd01a20a6f10cf51ede213e308513df2102967839fdba13db15e27ae1ba1af116bd09e99b,0x8504d333d09d791a281613f7084eacad21065ddf589f9bb2a89dac6bf65108503c2057318a058501c2806a825cf013ff09fd84fdd13a144fcc259f3880720f40,0x28513c0399f50512c288edff33f7fe733d7fc510c287e143b1bff399fbff17a285e01ccf5ff1067a050bc19e2856142702542142303363cf141f0a0d86fd8a0b,0x8cf5533ea20523c291614870a4190a298cf147f0a3d8128a2995414770a39a0f451bc8cf14851ac28ce14631450a2f814534e678a2d8515c0514530a23850fc0,0x852ec418cbde7f10a5f8cf14bb16dc4fec533f3f88a5b8a852cd9e8841a6e0a598501d5cbde78a578b38295614a72ce8a51919e293e28a4d8525c93a29264678,0x7e7f14c709ebb3d26f9fcffc530c0a5b8052bc293e147b0a2b8535c287e2086810c534c299e14270a0da1b1dae3025300858ffc531c805156d1bcc3cf49b8a61,0x44fdc29b80e14147f0a2d8811a023142b0a0fa1a1dac302570087a474ffc53cc29de14eb0a738538c288e14df0a6d8ffd6c1bca316e27a614bf19f51bc8e9446,1]) (by decide+kernel)
def s13d6_18:=s13s 56 [0x305f7860b609e183d823020fbb8117c55e613cdac7e2ae809e2ae20be2ae08be2ae6261bd10ab98379836b2fb24982f8ab9a307b157a5f307e30c8e5f645305f,0x800c1bd100306f3400c1ec018406d1460bed8c17d5182d805460f668c083d9b7982f981b72f8d1982d8d198107be820be681183d800460da001183e843982fb8,0x198406f1933080d6132809e6132037a23080de19260be1c660be32660b66801835801460de00c0db9bdb00306f00e0c1bc02a306b0a3004f006131bc018986f8,0xce9a307b346101ac324c203787]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_18:s13L6 s13d6_18:=s13g6 (s13h 500 1278 [0xfd150f020353b150b02a0e9c14036baabfeca2a0e12ce0a81aa562510a7faa22d7e9020d932d107b2ccb7b280e0a7d842296f1a829ee1b96f042b9dad48514dc,0x541bfd0152f08402a5e152b0a938548c2a2e151321151f4e564b50a8daef4543c86b481428863b101c140a1faa7622a2e040285e1b0151300a1d905fadff6f1b,0xead0a2b8073b142a9ecf41c10514d5c6c154b0aa3848a01edd61d8a15430a9f81054ec97620a9b840a99aa0a2786c13be23b100a01c144b1d88a239bc4c72a81,0x2b0ebff0477c517d53b157f0abd8546c0a318455dc02ae6156f08071df0f8a2dabf65156b0ab38ac42ac66d1580aaf8155b0a8fbde0aab84dc155347c54fc2a6,0xae6eca28c615af07c51ad5fb28ad58559c5602b4e42b46151f0a93bde2b36ac159f25d8c7c566c2b16159702aa6ac146743455bc215937650548c2b1e158b204,0x704215c70bbc51ec15fb15bf2280aa58415030a3badf4537040ae18428e66f056fc2b7615474e204842a5e2ffc56dc3399e215b30abd854ac5e2b1ebff0b8d62,0x113e9b9caa21c10523c290e14dc574c2a960572c082bb604522c2dc15d74e5500ae9815474e24290e115cf00ae59050147f0b]) (by decide+kernel)
def s13d6_19:=s13s 56 [0x2fa23170de2aa60be21660be89a1837d8305f0d1305f246131ec918987b8848c1ed112307b346131ed11a307b35d0c1ecd127983d1a1fb307a19d345b19d305b,0xf0eea62f8818fc40cc17c40d317cc26986fd860be8163f40b305f1a5305bfc60bbf8c17d0247e81260bf1111837a23098de60604be89344c1f91203983f32198,0xc9ba95c3e4dccae1f2d5a560f94c570f94c5f441f257441f25f0f93752f87c9b997c3e5ab4bc48f4c2569c60b738c263d84a984c7bcc60be3f26131f84f4c263,0x1bba62fa21af4c6f2c7a632707]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_19:s13L6 s13d6_19:=s13g6 (s13h 475 1264 [0x4af16070aff8580d5e90afd90affabc4857ec02bee420578c081de678589f15f302bde057adc48f8a188115df02bce110ad98578d382bbe4dce27c53dc281e09,0x282c267d4620a67aa1445164452bc2bb19f40414ab34e8a6e0814a308529cde0b07908a4f852bef6028526cbb4b3a8583d5053ec24292610a4b9bc155e0b0584,0x7c2c660155fded88547def0551b10b11aa0a15574e26d0d82c5e162b0aff8589c2c4614c73787fede20b0f90b0d8554c02260535c762038c30db11617029a601,0xcb3f9c165302c9e0473f9e6acfed82c36164b0b238590c2c7e6e90b1d858bd5102a166c16070aaf877e02812b624efdb0162b02ab6041022c6e6c16270b01854,0xa718445d88a6f823db108590c29b66f42cbe0595c2c7e59fdb82cb6165750e8b1d8586c2c1615f70ae38558c2450d0a1aea37b87118edf1812d8045c05a88592,0x358471b8f8b37828d8937166b05a8d80e0b3384367751b9c550587c02ad61040a5f844f6c2cc66c14eb0a42c3e16d0b2d8592c8539cde28597c216470ab38108,0x1410167f0b419b059bd53b14859fc2382cee9c42cee0459ec07db059dc2cee11c6e3e0dd416674e2166f022ce603ed82cde0b51b01c166f0b]) (by decide+kernel)
def s13d6_20:=s13s 56 [0x209737000412e7ea40825cf80825c21cfc0825c484fc2260825cfc09c04b9f8104bbc3f020a90973f02097107c0412e20fc08874bc089d4bc12a35e98f66ee3f,0x41f67e041521f67e046f25e041725a041725e0412e98fc0825e61fa2020973f220412e7e0412f70fcd0104b9f8104bd43f1a0412e7e0412e80dc0825d01f800,0x2106d7820be34608be083ec31cfcd0107d9f8107d923b020fb247ef8083ecec68107d9f8107d8439f81380fb3f020fb787e0fb0e52f020fb0e53f320fb2f32,0x1054bc3d82e85d05d0be082a7a1f410549ed9f81054b2c9f8112107504f041f41072883eb20420fa082a441f4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_20:s13L6 s13d6_20:=s13g6 (s13h 605 1440 [0xf789dcc86c7c5deda7cbfb1c64b7239f4db186844482dadf5897247d739828945904da77928dadc635b728cc5a85d83332b04a2b5bc41085a1343e032128116c,0x95e8dacf3fdad0d44ab14d337b9194682257a3594d90ec6d0191ecc5a2bda379ecb5475a8cae55366a37ec875563526295580837b0f8c9ad2f2c664f657d82d9,0x24cc94322ac2ca1d30e66a45fe63e69fd3fe46b2f815b85d87c4998893a5e8ef4ec2cae5773ef10402bb47d8fa10576ef93326333136a7dc7e7fa8fa84113e24,0xc746bca8cf105f931db346a73cbe085409319a86c0b74f7c6401affa5bb650d4caf6c9183220aa54c427dac06a209459525ccd5b1f35815dbc81aeb070d9697f,0xa8f9685ba59239c4ff5e28bf6ca1a36e782053fc427c90bf42ca1829da923567a31d06cb19650247636cc1f642e942f52d02436b6cd1f60c83577c3b346572d0,0xdd9f906222da91e5739229f4c75b78effb78ab83af2ab6ff4c6ab6f2409aac8fd31c8cee848a7d118219c55c681a863b658ea20662159b3415ea0e8d9032c116,0xcd116cbf4cd94cf0e221d203c2479d8fe11a0edfeaffcea73a804be011b2049529b169b49aeec885fc93b]) (by decide+kernel)
def s13d6_21:=s13s 56 [0x278a3822fb26808f6c8d023db20872fb21212f889b22fb2705f0415280de0010549be9020a93e85484397dc05497d905496d9020a93d823d12f8265f2f82785f,0x33bc3f023dd787e0870e52f87289097c44c394bee0394bef0394b609e0729ed36c117c10409759262fb2985f88c8be89917c51c5ec9a16d91a2d82a65278a382,0x9c5369f81383df3f3c245b00f09e09e0639eda02787b04f091cc13c247b3409e1ec13c406f0009e1be902787d087785f70f0bf4d608be0a9a4be1f209e1dc15,0x10a2f827028ee08834be]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_21:s13L6 s13d6_21:=s13g6 (s13h 478 1190 [0xcc20409a305e1158c318617c097b185b00a1af50517b184b0c238615c30a6182b34ea4e318230309e183f0bdf828c259af45ba82308e12a70c21a47b1417e81,0xa188f0c3f8619c0c458611c2f9640c1f817c722f73a8c44310e3df18830c3f85bcec3187b0c3b8f7c7ff430de061adefa4de771d7430ce2e2308e2f73c0fdf06,0x8c30317e18af0c5d98752318c5baa0c59862bc315663d4906314e21c1018a308627c313617ff03106189702ffe494631260a2f862fae3106186f02ffe9974ac2,0x8518e30c6f8636d512eea44317cf054de711898f8431ae3df0a318e4de7218c6984319e3df426061283196f7d26f398d20428c61818af7be9379d0622f6318e1,0xbbebc510c31c6ec418eb37431f62bc2bfaf430b66e0c7b8af40287e18df0762b7a3fe31e618e70a1786c615c31de17d32143b0c6d917e309e18eb15f8a18e715,0x3408a89817ef4d6342a1e2b19130c87a6c18232169b463bcba41fec670641c320626e1971447c61edd88aa85a5d80f60ffe09378d15a0bf408c7f863cd380d15,0x201c6e705fbc2a2e09a47382d0414648c213f5105f8c8f8641c32360bf16d0c858640c300657d10beb8431fe19170c019201d418db20bf19130c13842fd364d4,0x19530ca78417b4035dd410652c328e12f65e32564328618f74d031ec64fd38250bc417b30c9d864dc326675d28c97864ac2d46192708]) (by decide+kernel)
def s13d6_22:=s13s 56 [0x709ee0917cd382fb8404f04e0be287e09c2637c404e0de09c5c37b404e0de09c123bfc04e0ee09c20378004e0de226e09e22609c1bc104397c13808737821457,0xe10e7e6808484de0890909dc0021213784389093c10438909bc324115c5d4116c5d4117da2c116f6022eec045f4d7045f1130448eff8117c44c00237c4704f71,0x811d44547a08454ba10f309e10e48be6821cbe10e809f987e0821e61bd10208737820872477f80821cee0821d01bc00208737824d92fe6045f0494210e7e054d,0x6c0011dc12a2f800415a7ea46]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_22:s13L6 s13d6_22:=s13g6 (s13h 528 1621 [0x87d712f72ad47d27d55ebc8f94ecc42f2fbad48963f2134beb97bae64dbf9c34240c023e1f696dfc9344a71d4ec061a8bda9a66c8d79a4611fe29461b548592f,0x17b48500e775114185535cb91eef2d76fd8f823d8835c044bd95d08788e771f11121520bcec522f9c11044ec4cf4bee676fe4b74bed5a43a5f735349d99d19c6,0x2bf112c244d5a4dc07067e3a7bb28bd0487a44be19dba5f258091ab49baae4bb5fa87ffcf49bd709f6bd1ef2b88453b1e9370d74b5eb49bc8b427db7f338588e,0xbe2ec8b72694d29617a86db4af9696de3ead084194ac246c009586475a8fb28b31c685b4d2a4e92212204091747c4c61c92277f373a32afe3730c632a471db3d,0x4164073b0fd414840419c2a10571538220381fed7611e951bed72f610fa2d55e1f904bd88d6ed2a0fb3ed72f64d115c82b1742450f63235d0a3fb168762597b2,0x45e53df518c4da914092b250ba2901953a8dcb5c88458e436c7e80e0849389263244e9bfa12463346670c2467176350a742dd2a41777a9dd0ff63507b]) (by decide+kernel)
def s13d6_23:=s13s 56 [0xb60008ced8002378004a8de0011289bc0021b737fe004ffc0011bc0020ad37000498de0014c37c40008de8800237800570ded000237800480da0010a3bb60457,0x11f4d0224f3f1a043f67e340901bc324120338718240671930480df99013f302406f0483a80dcd012037871822b8c9822f800550de6800237800428ce0010a37,0xf9a021a73f022570e6089263b822530ef101123ba20448ee36a08be08954399a045f046f6570430e4f119044f37b1f8237b2f822bd2fa06822f9a05d0fad5e68,0x105a97c3bc7e1ded0be1de08bed011129]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_23:s13L6 s13d6_23:=s13g6 (s13h 614 1467 [0x869addba5fe8d339158d318697c34b61963008d2b8694c25aea0d259007972f7018d21ab016f20d278414682c8692c573065e347e407a1414660c07cdc07ef19,0x2865dc1ef917f77ff8d418690c85fdc371a7f1469ec34ee7ec656fe0dd118ca98bec69cc0d05bde5658b717f347c4560ca783f5eb49bd41af5a2f68659c20d37,0x6aec82edc306adc3566efd30746abc8ac1aab0828d5386a8c34b61a570d4f9158d4d8befde352e0682c9e5676e82810d49865dcab51ede301a8f7bc69fc86a2c,0x2359e5ef1abf146b2c5e2ff606a6c357e06a4c5f5a0cbd8bf9a3e22b0f175efbc6afc5e0d6383f5ca33061ac36dc31a837be46afc330603f5d03efad065efaf4,0xd6dab8a9bd1ad72ac10cfd8b381e349e420cc397bc4db461f1919df219bb0abf1ad321a8be74afa7460bc233c3af46aec35561a4b02ff61a9b0d45876e1fff92,0x204da460b8986b9c47c6b7c803c17bc4da860b8781a4f07c661c86bbc8537a35d643506b9c337614e07971dac61f0435c641500962e161adf0d058a807040710,0xc151c1493f505090c5994419d885408d83ab8c218062bd5f8ab4bb01b030d7d84746b3d0d819218a72cf26f18d7f806bec206bdc0bae11af30171860cc20406a,0xd81993008d8b81b130203e86c3c579617a1b0b0ceb8af1b0757066fd5e8f7825ebc463e0d8384295ffbd02038203891d188101a170cc790ce27c87040628c211,0x463696a8368ebb07b40c098c025e9cafc1b3b0d9190340e19972117df0b8d86d0c58518b70d9f86cec0d9b98518366606cbc36560a21b270d91979c31b1f08d8,0x646c311617e30b8f86d6c86d5c811b530da781a070312e9c435ae1a53544a10dd01c703ad]) (by decide+kernel)
def s13d6_24:=s13s 56 [0x45d0a3045f1f51f821f52f9088fc844117dacc7e09accbed623f04d625f680a61bd134046f0560ae0ac17da02b0770d104570d16808ee08264be16a3f6816a5f,0x249344f341225b3071f9a3072fce045b9c08be12a08b64e63f273045f1e1045f1a5045f2b11f822b12fa82822f82a732fd38822f8aa822b885822bb4045f0a30,0x15a20fc3e63b6b71d8d180278d180106f1a3a7d107e0020a20dc29e4841d9394417892c53cbc4934f64e6b51fb46b52fd3c84896e9dc244b4d0244b65934ea5a,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_24:s13L6 s13d6_24:=s13g6 (s13h 498 1564 [0x1809b84a9d1b071411b2b034b60a090dad8457e095231a5733a38ac73ff880f471f86302670099aa2ea31b6b033d60622c2e831b67036c606d7c367e1b275490,0x2ed0d6d8698c5191f0c4784ce0e2a1e8c3f04604d6d7f47d29f46dfc0dbdaa0dbb86dcc2317ea487878d7636ae157e0a28da186cbc9541a5f085199b036de3c2,0x1180a3840bf1a1b8f08efc602861a837161b8750e88d3390ccfa711e00c04fc3506e0c36260667c0347a638350407040706ba18c70da986e33b6282031861b4f,0x46e7c206a0dcf840833834de042ef07efc66f6a0d3590cd381b9b2ef46029619dd1b07085157effe86706c5c23586372e40cd192ef86372619fd035860dc38c,0xc635c2aa8d47f6c3ad2ec470454e0883db8c06e9def066cc0327a36161b0700c67abf4ab49baae338e18cb215c1e7a4dea77430f8cd794e2403746119af12fb5,0x67118e08263835108ddd810ed3835154062b18e080d45386fa63820d1986706c3c0d3990ddb86ecc0a19b767e930c6ebc2375601531dc8e88d87811a0f20a930,0x6a775100e20a37a6119f517118bc0c40706f3c0c7e10ed47506f2c05888ec6f1cab1541bc30243886f0c3bea088df2b0b05fc1bbf3bcaea37dbc6a21be0377e0,0xded8ac6f5c80adc64d188]) (by decide+kernel)
def s13d6_25:=s13s 56 [0x63f23b685f3071057343f620fc6800837801420ce0050837b60020ce015083780251106f0015a20dc01c0837ec004fd80041bda00106f1420ae005083baa105f,0x4279a11b2788d8a2788da7393c46e9fc9c237309f1046c9e237709e6846cbe4a698be4a730bf1094cbe8894cbe4a668b760415da581077099105f6834e20fc47,0x40b73a817c786817f6502e8d2d02fc44540ce14740bb5023f694261bd134a06fa160be6ae3f357685f354131dd11aa077a057a5f40da05fa1d0ba6a8743e88dd,0x59e5e9d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_25:s13L6 s13d6_25:=s13g6 (s13h 580 1783 [0x690418dc9a5cc4721796efae27f652f41068b1f0415f90c272c125f25450219475a5f2322dac4192ce49270c09c7554817ca0bf041964d0a8270c4b78d6510a4,0x101c97864d56a09db10d0f14a438605ae6ba5f31f10d185ffe0c7797d963e1f514ba30bc09d73b43de1512f0e4274d215d56914429275e5b5894535108193261,0x145ad26e899ccf33d09e3002be1910abd14a2c5a250c743f92de359455fa520fc6945049a4857b5f9348c24277c202aea83203886a21c31120c7610997464d23,0x2321e6dae5fd949ce23b12919028592b2e2a9d889220a2f010a28190ae239dfbd4e55014415d0216473c10cfe9bbe831495854de44562d13ec326b49bca53c0c,0x382135bca288137b0df86bef64a1afc995faa0860391fd48fccfe8a246014e2b658d6149ad085408fb9ca14667ce78240282ca13e2a95c9a95b259ccf049a038,0x9c4204132aa9598e48a508085e4ef3f190a0b0894cfca745040db1223d1df8a5b09b50280d22040bc41b5843a53a28286d84ce04fba70a76df888e0d446]) (by decide+kernel)
def s13d6_26:=s13s 56 [0x4ac006a9b8006a923f000d5406c0d5145e08f0d52f001852f0008b2d0008b2f000ad986e88002b4dc002b6e1b80056a036000ad406e0ad145e6c15a5e0017e5e,0x9e14e3f00a891ec52a2fb6545f0a7005f1011f8479a2d84780986f8811e00de20200be11e6801ec23c020368478a2fb608f2f800d5986e8800354dc00356e1b8,0x7c4144f255145f145865f21f145f145965fd828be3c628bc4f228bc0055c3789580146f002901b400a406f002a61be200146f6c888ed8013d12a27aa245b00a8,0xa245f3428be29013c00a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_26:s13L6 s13d6_26:=s13g6 (s13h 733 910 [0x1cf70e7f873ec37b61a3f034736c08e7b8a0d8350410ba111b83476073cd50735c511ce30e6f81cef541ceb0e73811bd70d1b81a0a6c4439c61cdf210f3f0591,0xe7182e2d80dff9051d1b3716c469fc0e7b81d17371cdf144d8e7f8a873bc21d130e87a70742cdc105041ceb4e3755d60d2190e7d8b28e7390821d070e819b2b,0x43a964d83a4631c456204752c05050d6023a8e1d430e9f811d3b08074cc3a5e1074dc595d41d23167074cc3a5e041d2b1750503a4e8fa83a4601c43a3e2b0a16,0x7163a861b0140e9981b104b4ef80e08501d63163a5e43605820e959b1041d5f5651d5b00eab80b1d3f05a99f1210e9d8749c5e0944873cc23aa602a23c1d4f54,0xa08ebf8475ec50eea1475dc3ae61d6f024244601d4f5428243ea823aee4839d90e571d7317b11c14211d6f0890d848fec4583a8e06d0a2f41475ac21f78501d6,0xf8c327e153320119c4d8245e103b2eec48ac1fbe421041d931d8ce550f6208ec79bc6a1503b261d8f008891383f6c09b114481c2d01d8b0231c5d8ec3843b060,0xdb30ed7bb2ce5701dab7652858e7bbb040a9fadf8963aa76207a2fef9cae2385ec768d50769c0a9ba71773880768c082038dd440ecf908ec48766c220a0ecd86,0x9c37d61957034778c17d83bbe28360a280eed8bd21dd70ee982d761639fe01dcf0ee5bb2ce0ee38770c3b7e2f63b761db74e162078aec0a80692c08b1cfb5701,0x1afd9477dc3526194f21030dfca3bbe1ae5ec725c3be61360ef99de3bae075cc8bfb12b97b01def0ee98721c3bde6c40764dd88cad954ecbc44dc1ddf0ef5877,0x521777890eff8bfb101c2fb51c2d071979411408ef381dfb08517822b8ecf88707b1172f]) (by decide+kernel)
def s13d6_27:=s13s 56 [0x8ba03717c3ac7e1d600be29a3f0029a5f340131bd11a006f3402e1ac4acd003580e85f0c51f862802f802480da192009e1c6009e326009e29313c55c27b4144f,0x283934554013c42c013c011093c9ec013c027493c05827868802780099268009927802498de0094c37c40048de8801237802570d600204ba2523f129005f01b,0x6c002b4dc002b551b8005f938016793a70025ce004f095004b01989a03313c784013d9dc013c694013c054193c035c93c00c093400c093d414013d424013c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_27:s13L6 s13d6_27:=s13g6 (s13h 777 1920 [0xf18fda81f2850207a0d05d0539d1080a2b07c63f6455e351a0a10d46075111fd44c86039d8ccd131ca4a461446402ce11869616261a9ae430d291cce08248f65,0xc4704bf860817b27510aba10b4517b05389b10b180ea20901c46789016a4a241531b8efa1ce26c15f63e3c609ba88050591b9c90422a91b0c39d048442028bd1,0x106d8fab7b1a82438a7331d5806cbb397f0f1318723a07668462430e430494d2fc183ee8aa08cefc1f2839c4daa8549f43738819199c4d82bec7c98c137397e8,0x4870fb281e86b3f06860c2b822385ec0440513982bb28510d09187bb388ec448a123a85ae6d0ff659aaf0b934bc56b75235e22d712c1d78ab6937dedc167daf1,0x9248d9f410a560146e016f0e2e820822e48858c042b3e9580519adfc7176a34e81612082b6ea2b1269d6fd454560216eb5ece2245b7428528d0b18a7050093a3,0xf62af288c914f5351c8e831fa095881375d4e144493c47b2a01cec442421d5020b39d8825290e3f7a0c1ef44039d8a05020445aa1082d440511c290e174210b1,0x5c94c79f9220c451d10908282eea14ec8751eea0fd74ac739ce17b124e394061fbd8697a20803cbd711c2f7ad4543bf9847e831ba09588136201e93def4111c2,0xc65f0d2218364278df694404915a1453096e65b0cb71a3634706074599a4a41ffeeffecddb3f28e4fd0721d1692c932aa4290ea457448739f89fa0ce17bf6a43,0x351b1ba48]) (by decide+kernel)
def s13d6_28:=s13s 56 [0x93d9a4013c006a9237000d5a86ef800354dc68006a9b8006a8a3736001aa6e001aaa8dc11e00354dc006149c0022c940022c9c002b6a1b8d000ad37000ad146e,0xc02a3780a87278b980278b980546f005964f0a300a8de00c2d51b801adaa373558027d428027806892788080278479a006b08f0028ded823c01bc944513c0186,0x513db00146f6c013ccdcd802709b8038246f00e2a1bfe00706f3401c1bdb3823b6704f0041a4f00a891acd00546b14a89e0052a37b600a8dee1513c29c013c29,0xd801f59bcb34013db1668037b60048ded8d0037b6fc00ded8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_28:s13L6 s13d6_28:=s13g6 (s13h 860 1987 [0x6338b2930881ce75f7fb34b2492320933bfd122a732b0a246b41090416425b01c10b2d94d25d0af6a17e348c64d5690c30e8b13e878783c2c20d98a34dc9b259,0x6a0633b9a63bf10c4a22e5e8b4dd2c8ef45d544ad45d5cd31df887ef28c824950cd3bfc1b10492d3bf50b98480e1b449d027d0f7461654a0c6704d04d11ecd60,0xd1f6503d0d6a58d4a185704470bd978d489743fd3eb1a06441649af04b0ef41b4092082c89f9a8854ea164f7c31d0f8c6085bbc4eda859c34bf4f74cf1b10593,0xadd041757515892359a3c3a527861ce62b92fd194140e6f496ecc8f18f797a290a6aed795205ec974eb1a923ae460f97670508cf650eb1a92314e0a013b0695,0xef455c602164ac0296c02e618bd122c8829bc4d8d1346a1180e364d8d279dba22ba814d6043be227b10aa4c414904928df7f82864b4efa0e14ed016706a1b40b,0x6094639c552b11d79eca209011abc3aa87ab8c9af3560e6025039ec18be0b67052fab9a9204e6017721ec7ea09a285398aa36bb54e26eb89e1cba22b01041172,0x46c10b5b8ea4d081aca3ac07ae8c39fc18c60b6b053b8298dd813b805ec323233b69ad2d66339a4ba294a7b3fa2815b6decb38829c65441669d8ceaa1eae3294,0x17695ea902e1e572f649229ae076ff671c95e70bdccc6f476fdba1cce5711c2f73598c04073b4590c2b41d5020a06da6a0e8332e821aea9a9dc87c8b61a211dd,0x738c50fdb5fde8d2f72c48d7e185418017f1644450d5dec65171a820a9f7945546c65791d445605f64dd69be90eaaf5ea63f223047d964b77cc7ebcf6592517b,0xae47acd77979f7f622af648c22861b4a75ef412986095881375c3cda47a5db2f75c2bdaf10e874fdfd88493e8a2f]) (by decide+kernel)
def s13d6_29:=s13s 56 [0xa0028de009549e0095451bc00a2c33790f80146f0028b2cdfb000a3780142426f003c628dc009e451b80121b7379a0036e6f1436e4f1f3004b1f3004f6b7004b,0x1b801c2d4370a68bc00a693da645ff0d003580a84f3402a1ac074279a01d0de6802629bc314013c314d00379a0049e6e34007ecdc0051237801550dff000a379,0x9da3f0c9684f6bb1da758ed10c993c9147e002049a252009e00954359a004f01b89a03713c06ea86d01baa1bd0540543680411a86f0eb004f0eb0150de00e1ea,0x4e404b095404bb0809e36a809e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_29:s13L6 s13d6_29:=s13g6 (s13h 661 2099 [0xa815f4a218ce94332e5e5f75e43fd94da4d0caf8697b19a540c191180e7624d4696633bd944d48aec88e73f2419c2f7290d72c91e7e594312442420a0bba853b,0x7389baea33ec97d72f60d1364bbe9b37b25f3d9467d61d2f60365b2d8b8ecf65634754760a34bebb70d41cd9a1f65e988d8c191eade98a30e8b4c41b916fdf34,0x42aaf42c806bd8467c88e09dc835f81aec177633c9b4e874989aefaf92f56f622bbcb92fafd95275c74bd87479174167d6697b21c91dfd0ea284e8c9e1d412d4,0x829843109f14e26c999228dd7520cf12e2794cf4b3e7117b03147395c05024fb8c7cc0fdabba074b831ad5cd4902dcc151e027f3bfe5ee6e8448d2280349a05a,0xdc1526ae6a481418061dc7a4c0d2e69660b4da239221477227caf389b44893e82c88d0e9f0d7aa57651a49e8d3a20e9b6ceedea2b94ae6a14ec9930111ceb860,0x3a326a491e95f201883c4b89e50028700c5813e3389b0874d01a3419b0d06c23d109f11cef860355a213e02680e44d11f65921d1140f141b453c40ea3063982d,0x47a01d66efd42818c5297b03a6f0c3abc573dba40e875580401a2b421d100e20a6e0c467d490413e87baa074121c8c6213e4d218753aa063b80b7b054bbb76a1,0xaa3608511c4576d060891bd86d8501caaa880e01b0e2aef58cb7b8e713608e118d46c872bbf63be861671360710d3e43bec60209e08d57ed883ac7ae7b03b]) (by decide+kernel)
def s13d6_30:=s13s 56 [0xf8fbd4b97c7dea54be3ef5265ea911fb5e9a2da76a027ee404fa8f17f4404f6bb404b4eb404b245404f0c919327d46a027545a02728592406ea89404e693404e,0xf9adc5be898be8ba17ea77a17fa26297d977a17996fa17be1ae87b67b344f24fe85e347b25ef8687ecf43f7d0bc687049c6934cbdb8724bb5363fa991f9a1f72,0x1408c3938464a049c72630e4e1193932704a9a2d9b88fcd662f9a0a32d9a3fd2d9a187258a58ecd0a596cd13e96c52c6e232689e2963f9c3bb03f4d51]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_30:s13L6 s13d6_30:=s13g6 (s13h 416 2155 [0x50e210718ea211cf1c7388980686d8712a8d88e41d44d88ef7180821355f236ce5190e366317f877c0efa1ce26c141e8e33ea389036a26c47103682b4484d4ac,0xcf1a91e21b11d44216780e482169200976106c062d01c5c0e2604b3c9057863603bcc72087a238d80ea21e805c621c478e312a1c40d44082044202820940733d,0x2f3c6abfeea29c399c7388be80d57edd449d4bd019c4de7f6e48a44227aa307b1056cf6c656c472671c9237514cc304073c6a4cc0710539060388cf04d80c101,0x68c55a80f19a1f51fd80e63c30c7863389ba8855108e0d46e449d018f12a63388baad10b86a14b35ba8ad9c6682638aa2a82238900855d88710d4ec4216d8751,0x51c42388110e21043b46ed537f0e71367]) (by decide+kernel)
def s13d6_31:=s13s 56 [0x178b4c9543d0a5922dd518ff7122dee67f2fee4112fee6912f6e68f2f33ed427ee3872f6e3852f04a8ec85c5e2322faa11788cb60938466a7c9cd7e3f2430e4b,0x2db5f922d9222129a26848de36b309e95e3f1b52530de886d491bec122f8dad52923f040a62f840cc2fc40812fa20812f969924c7e445a648fc5a64ae1e93d49,0x7125f225b05e2250992f343ef2f344b12f0d3d82f0688d397869c264bcd05dcacd05dcbcd0d74bd38916f3122f8f0922dec245ffc48be6e248bf111123385192,0x71360be1a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_31:s13L6 s13d6_31:=s13g6 (s13h 559 993 [0x32e13e0588882c3604326447d46c4f88e20a3c96109f021770241c442de0ae9080e369fa8887cc31460881c8880c0d3a43fe0403882a40897887ec20392968e2,0x885c9b457c6d56035d88670884ce382442e221308ac075f48a2551206c2ae190e110781065d01c220f03510208a9c5d90cf84719f4040794c146ea0f2783b044,0xad39d91178222b0204a7cabfa851b9cec5081b0422661b1e6f26e444e222302095e3cd60a9b910f84a8c22bc886c3cce110fbabd26e3cc6431be452ba55e9370,0xabbbf6cae33ae014445e4443e2f12a3111d937088dd5c580d504221b10fbbde9b844661205ba8446e4337e15ff00a223357b7edd41b174e098e0b0e29c1ec088,0xabba112b8521c4f0d8f8894c2145dd10893c36360224b11238420a0d8da7079ec86c3c44860155c889d9f89ed9b079dd5c48888c1f015d880f3990d85888fc02,0xa38a61b2f2ceaee88892c8089cc0d9386a20515113781b2b3c03089ac044ae122474e141e11a2263112984899c58d93947e22263082ace912b8225f112d84b3,0x8ffe2451e4451605da0a368611137113b822870367e226b04506a8510889ec47e9113f846cfd50670a86cdc44f6ad0840236661044ee10a82c48100d99947f5,0x2229703daafc8a4d51]) (by decide+kernel)
def s13d6_32:=s13s 56 [0x60bcd0374be1a2888e3063f683065f099984f441324f0d31f86984c97c2653bcbe7ca1325f0990b52fa7d84c9793e4264bd60264be1a21325f0d3685f4f7685f,0xa47e5663f441464f1c31f8518e197c28c7d4be14754e5e0a337f2f2548fda6c27b41812793db427b618bc3747e1bb60bf61a6cbe9c760bf602d4be6fb60bc81f,0x3655a97eacf617f655897b61629793c47ffaabcbe557f8bffaab4bdf937cbc5fa2f4434a4f45f89e8a712d14e27a2cc4f6511fa2aab2f223d52f3358fea]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_32:s13L6 s13d6_32:=s13g6 (s13h 635 1564 [0x5537384586ec8afc115d9bc8adc03851088acc47e91157848aac24454e1488a7c3da157e8a1151812afc8a6cde148a7c45369c227f1133828114b88a3d5fca2b,0xd19169aa1167b3d1ed63028b00c98a3d1e41f6322cb0db59115d88abc3d1608b2cde2045460afc283d0e142ea322c73788f418a918db588b1c456e22ab5422a7,0x301970d422ef115188a2d5157effe09137aa22bb6148bac45ce22e3080f22df05e70aab8083d9422db045ae2d7e36d69c3ec63cfe1c570dadaa30038747350ef,0x7c0c5fbb0ec717c36ee99c7348c8c2cd88e118382303082836e60b22ff0917dab22f776454e2293211143889cc082646ad8c6a762353e3786af0d045e69c46d4,0xd03bf079d8f69181498067c4636a8462e1b7f0cca35d918986d9c460e22fb1bf23130d60452eecafc10ae0dbd8df8f6ba0c8c3c57330c6d9c461e2303117b88a,0xc0b23330d811979206e4c88cac591939b2323541e9708e0d71cb70ced88bac45ce0a463e9c4d888b7d383d882a81c21ab0e0d872cc36ae21cafc6d9cbf8e1c1c,0x9c46ca301ab0d42343083046119b83046b661fbf8919790418dc3b671803464467e4371e120233b0919b86e5c820c6e3c246561017e31b8f1823123270210877,0xe0cbb96c630ff1235b08235711a986a762912a35206469e0b05d857422391fd85c0c19c4d88e242147ea1448d2ca38825c68405c7ca0373e31c42383d364468e,0x6c3de12030437d80751083de0591b386c235b0351e8f6c50d4788f0147bdb8122351063b10c06cc246c655072ec2338e248646be9c4d911baa0cbb8931a8c3b7,0x5441b436c0bea21b821082f02c6c236f360e01872fc339e050e0185d88236b3708d7c3d3e01550537388]) (by decide+kernel)
def s13d6_33:=s13s 43 [0xe7662dcecc5f095cc5b095cc5f69d4c5f9c7165b9c7165f9c3f25a0951f92d661f92f4e13d2d04a89e9682544f4bd984f4bd3a612f34c2793b8ff62627ec705f,0x62f84ad5d968256ae4b412ad3e98f612a3ba98f756e12a98f612a5aa98f65aa98be12b38b799c13f31ac97f30ee97cb47317f320997f327e97b31af978b45317,0x270a996ce06716e755e96a71f196854c7f3854d31ece067263d8a9a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l6_33:s13L6 s13d6_33:=s13g6 (s13h 494 1650 [0x64716101cec5546c446fe01ec8603761238711bd88ddc46c623832223f0f5387a8c0808e58c6bf1dfb753b3180db848dbc46fe446f6237711b188dcc824bed37,0xe01a10ae47469c484ef3f488e7c0e80c1239b67e562ec14d8d4ec410571101101c8fec4353b0411cb802cc4726a9d882091ba3238f1b6300b32051e0bba88374,0x1b87c08ecc4716023bf11dd841b8365462039d8a23b70853706476641e1f411e2ec08ebc4756ae22690c440723fb287c8e9d505047f667f6d11cf8ac1d018208,0x8f5988f6c479e14e8688e9c3d8d711eaf0288f4d1fd91e587aac47ae08f4c476e0f2edc7f750a11e788f2c2478e3b123870d7188f01ae329c77b607c8f0dd885,0x8eb97b65879f801668fec8f9c47561088e4c29b91f388e9c2111c7ab8089b83cfc8f9c47c6140a3c17611ef88f5c3c262b88e17b1eb711ef88f6c5db10fa5d8,0xc47c623bf11d19b46e0ce01a0a246a66546ab891ddb3f6ccfe20469e23e311db88e6cda1d01a010ec14dc5ae6b0dbe3f3f23af0016611a434e46de26e0c8e5c7,0x1bb702029431d75f079fb611a982a2bb44301bb32121b167e14048fcd39d8399e11bab11f781d8c47d608d3c44864246398e1a0f19f817457133f6c4e06808d5,0x2357112187aec39a6]) (by decide+kernel)
def s13_d_6:=(((((s13d6_0++s13d6_1)++(s13d6_2++s13d6_3))++((s13d6_4++s13d6_5)++(s13d6_6++s13d6_7)))++(((s13d6_8++s13d6_9)++(s13d6_10++s13d6_11))++((s13d6_12++s13d6_13)++(s13d6_14++(s13d6_15++s13d6_16)))))++((((s13d6_17++s13d6_18)++(s13d6_19++s13d6_20))++((s13d6_21++s13d6_22)++(s13d6_23++s13d6_24)))++(((s13d6_25++s13d6_26)++(s13d6_27++s13d6_28))++((s13d6_29++s13d6_30)++(s13d6_31++(s13d6_32++s13d6_33))))))
theorem s13_l_6:s13L6 s13_d_6:=(LA (LA (LA (LA (LA s13l6_0 s13l6_1) (LA s13l6_2 s13l6_3)) (LA (LA s13l6_4 s13l6_5) (LA s13l6_6 s13l6_7))) (LA (LA (LA s13l6_8 s13l6_9) (LA s13l6_10 s13l6_11)) (LA (LA s13l6_12 s13l6_13) (LA s13l6_14 (LA s13l6_15 s13l6_16))))) (LA (LA (LA (LA s13l6_17 s13l6_18) (LA s13l6_19 s13l6_20)) (LA (LA s13l6_21 s13l6_22) (LA s13l6_23 s13l6_24))) (LA (LA (LA s13l6_25 s13l6_26) (LA s13l6_27 s13l6_28)) (LA (LA s13l6_29 s13l6_30) (LA s13l6_31 (LA s13l6_32 s13l6_33))))))
def s13_x_6:=toC256 s13_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13_n_6:1891=s13_d_6.length:=by decide+kernel
abbrev s13L7:=LevelN true s13_T 7
theorem s13g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 6 43 43 1891 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s13_PM s13_QM s13_C16 s13_K16 s13_t.perms s13_x_6 Wp hs=true):s13L7 Wp:=levelStep_fast (nl:=1891) (nx:=s13_x_6) hs s13_cfg s13_l_6 s13_n_6 rfl h
def s13d7_0:=s13s 56 [0x8f4c2f443c5e4478bc7831cbc7ae1784acf179a1e2f1e245e3d50bdf0f178d1e2f1e404e3c80bc00f13801e2f1e105e0478bc78c17b81e2f20b8f83347c9fe3e,0xe88e8bc89d179d063979d5c2f095ba2f34745e7448bceaa17be3a2f1a745e74809ce9017803a2700745e7420bc09d179d182f70745e38d1f0a48f836c7c79317,0x2820bd48a1781142f141af2f14305ec450bdc0a17b50f880fb00f9d262f3a985]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_0:s13L7 s13d7_0:=s13g7 (s13h 1050 46 [0xf52afe038dfac551b97da090f6e3d5fc6fd7339cc957f144d4f72122dcc472b2fc8cc072b3b1b99dcacc71b21cacee059b6779d7339ce7399de6b9d41199deb,0x224f68b6c1aafa567771d908684fa1e73a9bb20dfa56df701c1551136f1a07f5cc29a206a29b7d81fd724a2648f66d9caf3f3310d44128513ec16c472bcfd490,0xa42ed46cee5734d3dd41e5fbf85d0bcdb911dcadbcc1b1aceeddf7426dab7f47d0f52279d04afbef5254c1abbb2fe7751b3b95cdb511e8ff5d742e0c88ee56d9,0xa8dda9d23c96c91911dcafb065dfd17961fe1f42e76d83223b95b7a9d8b4250757be3d574acef0bad9202d45b4b06c0f2dd4162aec826dd8fb707a56779bdec6,0x9ce850bc91e567731c1a88e74ee56a70b9289285ca0ae415364cf6a77a9212493249925c95c92ed4ef39849352499cc98cce65753b9b511fc47dfc415dd7bd0f,0xd4acee4928992253697ea6e99fae6621a8825562a42c2e0785b4a4fa8ba67eb019c29d11f442e0d4acee352444d62448964243cbca66fb4874f742fd63233a95,0x31e8a410a82c49f6410f5d74aceea1647d410b5115f9076816bfa3629a95c93a8a4ac55f4406d4478eb4a7640df5bf4ac6c148e755f5164b6b90410d029d2745,0x39ce73269f959dc2a4dd0fa75d3b244919a95c8d42fd4a71b2e6a572085257a292b2c6dc70a8ff63e5d874ad9f4ec4c7115c814ea40cfa0d97352b90ba8a4aea,0xfadba762995c924a27b9cf9ab7b2a382b7b2fa567792427309254e733bc8247d14fcae4117f96739ce66fb335d9ce739ce739ce73ee9fccebf3997ecce739ce7,0x1b97da090f17f8f2f9ee9fecdbe4b727b0b1bf3d6b9ec9deaf6739ce73b6e365136f3dc924e61e2ff2df9a0ebdebee95deee7ec97ea3eed7f9319ccee27f2a65,0x54909254ccff50743dff6df6e745fbadf55]) (by decide+kernel)
def s13d7_1:=s13s 56 [0x11f0d98f87147c513178a4c2f44285e4450bc5031cbc52e1784aca179a142f14245e2950bdf0a178d142f141c92f14404e2880bc71e50bc00a1380142f14a05e,0x31f0588fbb262f76985e89d8bc8bb17bb06397bb5c2f095f62f34ec5eec48bddaa17be762f1aec5eec809dd901780762700ec5eec20bc0bb17bb182f70ec5e31,0x38f2c5e00589c00b178b502f16105ea458bc08b178b0d7978b182f622c5ee058bc24e3e22]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_1:s13L7 s13d7_1:=s13g7 (s13h 1023 355 [0x17ae93e399d81fc81fcea293b9d7b333d5dd264cc3fb0fd1aaddfd2b24c739f998908e4cf6a4ea264a24ec46574cdd0228617f973f39c363f71f49ec910be779,0x2413b89f84893da105babb24d0e4087451d179dafd90fddffd2b3b94a311c20068cff733bcd4497ae7a1e97ee9594635359f29d2bd0fe49811e92ea0b16bdc1d,0x2dc7dce11c39c9db567505933bcfbe3a468cb61ccc13b89f939c9088184cec65d18bd90e1d218656772b864a98b77749f19dce4ca7511e40ee6e904320c6550c,0x192249209de7b2597479d2e8f48f192032ec677223bc8764d06587475d8f9fd93bfbe91a323865c0c9026a35a205c0f3dd1cf4b9dd92b35f787448d195433b85,0xac28482508cc706a239d3b95a9ce17251250b9415c82c6d4ef25bb524926493249925caac3bcd366739a9ccef5a3505ba927ea81d557bd7beba8831926323cbf,0x752b924944c912a34f74cfcd73310d4412ab152161703c11ed0cf4ec53d2d601f386ba86f8822a95c8d4911358912259090f17f952d29d2bd0be8fb358c979d4,0xa76447fa97a772b6fda8580d8fa95f0b396fa48cda897b1edfa0cd4acee4e72974440dfe88f121d31d9122ea3e9dcada740f1149d03f4596dae4105340d749d1,0xeb99dc2a4bd0fa3b7bd244919a95c8d429d9c75d2e6a57208524ba292b16fd71c2a3dd8f8b3e959db8e8a8e52e812e821e839e97352b3b83392bb38a410a82c4,0x8f4acec2413bcdb92513d95e6da5727751c6c487a779932522492ca99b7dc4fcac9a90d241b92e8964d49095323e54d27e21ad779b6d490924b9984cc0644fe3,0x3b519f5e7483d2e7c054f4adef49ec9ae17cee27e13506a37c6c7785f2b153273922a921249312247b90977b735ccf411f56f5774acbe08ac96c926489de6dcc,0x1f8293b88278d2bd264bbfb0fd1aadadcf617673f3310ce22603ad778c95fb40b6a]) (by decide+kernel)
def s13d7_2:=s13s 56 [0x4105e0490bc90c17b8242f0928f82947c1363e2c98bc5a617a2162f222c5e2c18e5e2d70bc25658bcd0b178b122f16a85ef858bc68b178b0e4978b202716405e,0xf8c17b13e2f707c5e0c11f0ef8f86447c91317924c2f44485e4490bc9031cbc92e1784ad2179a242f24245e4950bdf12178d242f24404e4880bc0121380242f2,0x3ea85ef8f8bc69f179f0e4979f2027007c4e00f8bcfa8179f082f527c5e04f8bcf86bcbc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_2:s13L7 s13d7_2:=s13g7 (s13h 1063 579 [0x6d21c6e4522a603922103b53beb9beabec882f07a567795d6c1542a33fdc82779a825733d778ab81d93d0fc4d8acfe375a1fc888aedb8d135e82038d9d81fc8a,0x7267a9b19a8dc5873b1af5d75b81d2b3bd4ec5107a051b04ef2063a438dc827791538a4ee3eeaa8a416d15d07490419bd3bcfef7395def4afc6e9dd46cee27e1,0x813f4ac984a1251252bcc2b10977275b208ef4b39cb642499cd4c179193dc9d7cd2739ce7399de6b10efb03aaa764b6492291406ba10ba038dc959dc4fc55445,0xae73124424152570641083a1dace90ba5ac901c59d41792bdbd153399224489654e36665e512e81feb2e85fac66482905ed04e76b092e526033413ac9a8a4110,0x2425b52bf41913fb7a4caf82ed2b937d48cfd8fda9d1012beed59f5ce753f6411b7bd3b95d4e92280fdef50210ed7220f6831e884206a5724e64e656699f69d9,0x4bdd066a572085273a325616fa0a6488551fd741d911dcde95d8e90e13448121a5b4c7439dae83a87ab7adba3ae830fb13b67b5f094545ebc95ec7a27771875f,0xfc1e32b26a4a99dc2a75d450ee0e925e6607f8f4501fe843e85de97352b3b822b93dd3674573ae3854d7b1f185d3b95cbedde880a2b89fa0dee90e14ae6a1eed,0x27799799592e850904ef32f293d1252bc95eb64eea3892f4ef309984ce6a665d3f2b3b8ce36664ba2993525124c2e444fcac9052bbccb54e0c90a0c9cc2e4509,0x282229eb8ebfec1e95e7d22bd6aba49527885f3bc84d4405b7d05c10be9be89484f9275149dc552424926244896425de5e6bd66baa3ac7acfb25f9c92e93c992,0xd45708f50f64113cec2e9dd36038b7b13a8cf964ae7713fa85cae43aef5bd79d96061f99f4fac9b37da4c977953d4f5c75ff60f4af3f504459c149e03ad15257,0x19b5ea361223bc827cce293b8b7a8406]) (by decide+kernel)
def s13d7_3:=s13s 56 [0xbc8971797063979a2e2f2e245e5d50bdf17178d2e2f2e404e00b89c0171797082f025c5e5c60bdc171785947de07c2c23e7c98bc89f179f063979a3e2f3e245e,0x8aa17f11a2ff04c5f45c0bfc0916cd702df0404f01c09e03817f8082f82e05fc5c0bb58a3f2511f9c88fdaa47f5863f0a91f981ff0305de15825ee157e5e5c98,0xc498bf8a617e2622fa2c45f3651786f8bc37c7e7e23f0cb1fe2b85fc4d0bf]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_3:s13L7 s13d7_3:=s13g7 (s13h 1128 796 [0x4e6dccef3ac429eaee8b3ed42964892489771427e930e144fd59d2ec7a5677a851a907b504ee27e29042a77d72dd910303a5677459cae57d8758f60f42d44779,0x5b332f282f94ea4eb2ecd6332414a42121d41dac24b94980cd04eb26a292b89b04bd2b26129124caf316c3ba53509754c7d66bade739cc2499cd54ef3993adda,0xcfae57a87b2213bec5e95b64d74b3aefb395a7939a9cca9e97ad3b0fa67eba89e526ba49e0a92b8495023eb2ec1e99fac901c65d4179a95c8a99cc912244b2a7,0xba772b6c471204b698d29d0bf6b9ce9deaaeb3e8b7ec3ec4ed5ed7c251517af257aeea9d7ea4b50360cd4ae413e4af82ed064b750a92b79d9bd10af22795f56a,0x15b8e2bdc6eb8ceea38a42a7195d42a5dd0f8efb17b67a49799d4acee29c70a95f63e2e3a772b85dadd1a854efae73a10fad90e14acee0a410aa3fae73b20830,0xa13fe57067fc872b0be498e09dcaea0921f32bcd4ecacee4a98dd430616a09dcac26bd46c193b95827ca15412b3b8a49240f9a8d959dc92f3a9585092b9dcac1,0x5cac7fea3683825607f5269b33985cb74cf44f0a039599f926711a4ab661b5109e2108e088872b3b99bb425a5727d01cac6f9248488d121da825726d24914c09,0x27c9457241ff012671090d86786d56eb40f887a95740b91e766d092427d40a96c06c934a6c853a47c420ef502574dd9c4d94ec9535161ea4e39c0694d0f21d11,0x6a540310b81e8ee2ad29cc9a92c9b61bad21d0d68890e9a636b86779a6075cd15c911c4374b0c9920877c90a8ae4a1264ce2121b08fc9457244710dd1a30904,0x41121b17bc5a487e4b88414d2b828874b741133a173806dd0c190a77518e3e029ba1d4830ad3c9863a6fbcd456e473510eb9995e9a2551017040da1d44770eeb,0x33563557104453b63a173b0638c38f3bac06a3f8d530119254a090fcd3515ce6d442436088f92824aa0417807c269210d45731b39350]) (by decide+kernel)
def s13d7_4:=s13s 56 [0x3460b668c17cc202798405f00609e00c17cc082f82305f1af305d1571f8ab982f9b6982fb628fd60fd6182fa868fc45c7e22e60be1ca3fe03f1c7305e27f305e,0xbe207e0841741082f820fb2f020972f0d7a62fa21af2f9638bcb1c7e7e62f0f91b87c8fc91c6e48e3f3098be62617e2182fa2305f3170bed0c17c9182d98a85f,0x438fc104397c109097c44c117dc0fc1382fbc1f82785f041ca5f643f6408be082a4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_4:s13L7 s13d7_4:=s13g7 (s13h 1416 992 [0x2913eb9dcac1105c243576412b3bd8c31ec8723331ff06c94832b95a4649afa0d9a6833993c35906141cdd3b9598e080e567795399d8dccae46752b0a0c91e77,0x7446e70a772573b95ce7326a4b33068b42426739cfef642f21683a8870c5e8609e81aae459fde6381da03d607de0e66320d1ff92b86ba0cae674d1534a74cf6a,0x7346923332672b15a24ea5e8d3b5c19ff2787217cac254732ba11c405c24924941d40f04acee05ee66b3b28fb2680d96195c824eafe82761664822b02e828211,0xaa907b5c6c99d445750b918485fa4ce633405cf66742c99f2b9cd492b1aa55b38d9a2f395828417f6b884f3b2b9c6d4108f45fd61d2b8df1123338695d44560e,0x6fa87a9fb2210358c6e70ea47a3249eb4602361b7516ba0b2f4999b3bcfa6388517a287910cac482374427c60d84831ba5703f113524ba56132507b6a560225e,0xad3d157910f8f8f6bef4a8841b799c1154a9dae364c4561563090982145cac154a1d10a31836139a14374063ff504aea0a4137b5c6ea0ff88ac2a8613066843a,0x9ade9ef2b1de05e7503d54ed72007ef6c16c9c83911aedd6fb40439d55d91d748f974586b90ddc1c98390ae5df4e0f341f783011f10fa4ae943b47b9fa74efce,0xc6024601c9dcbdfddae458c91187c7b44a8e3c2706dcf9194ec924a989d535a9248219331495eb2e82032bb3faadf6b90e32f6cee19208ac261d4315a324ba20,0x5cc498c1ea039ae73a88242c822c30e5f1cc03d286779ac6a24c30e7491d62101e17a88ee12f8c74a1d74d29d3fd47d61d79d0452b1b0e37c47308eb31e963f4,0x34c0e99197cac3688e07c295e1b2d040f9d91e6d03e40fb7514c06cd4551b42819aed102091f3b06a0d42a99c7a88e6b11c2898d18d88eeab1a82227cce3d447,0x4e66fa34fd8f2b4a423469231922970f7c18aff58df4dd243c2f958a99cc91224b2ca99ccbcc7c813b809cd39287597e739ce7376c3651353dc84bbdb96fccc5,0xa4fabc0e3f19585fe4068fa93b325d924912b6494f87ad9af39cd2d637087190e9c1de63e0c6056e012b17e8176d6f548565f903c100e37c42e07821be2ad291,0xef40bb75faa491927fd274be18217d4d632abb39cd275881c9e367d69d26b9b23368720cff85f2b9cd27a24a084d801c8e32b3bf30324995c532fd9cc196ab59,0x15f804cd2ba05c9dee42b2fccc7bd161d32061d98c6c40ad2311dcac99ce6c7b2182355c724cb69a227eb3eaeeb2437b072c8ec61e3a3ea87d58cbf02bb00979,0xefbd676074b9585ff306026e1bfae8cc953457937071f5cc721703cae039d959dcb39ce62426d9263e4fa73ac3ad7a4e730f67daecf8df91ccc3b4c7950fb618,0x1c81c443a3c77e0f531fba302c3009f8bcfa088b1f6bfe97a24b8eca12fa9ac66649345ed7b27a5fd51ebf8dc831ccc90f9855ff0be56280f984928291efb510,0x492a68aeafa7d8c3ec90c073b06a170644772b2ce7304ed86a497a1f6dd7bda3db1d]) (by decide+kernel)
def s13d7_5:=s13s 56 [0x2c91d9648fe91a2f824c5f0530bf10117d1022f820c72f82b85f12b045f6808be08915c1122f82a85ff808aff0117cd022f82404f0480be00113c0022fd2045d,0xae48417fe082b9a105f10809e00413c0082fd0105d36f1f8db8fc68c7e34620be4963f24b105f043f105105e14f105e3f5179248bc9247f49a17c244761223f,0xa170bed2817e8542f9aa05f11b1788d8fcd9c5f58e3f2531f863882fb4105f242]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_5:s13L7 s13d7_5:=s13g7 (s13h 1360 1178 [0xfec27ee14df0a6d814d72ff8a6983d081d74292e147b27a144b14503c01e5eba78a27857fd971b3039c87a90c2f8a67ab05dc9ff8a638530c09df813376a4319,0xd8545c281e151302a1e14e3027be13c307a223133b0975902a164f147b0a838540c5140f4e43d48629feaf3f229f614f70a79853bc29d614e720538c0b576b04,0x53f02a76ac6a0a9b900a719082966149b6ffa141300797066066a4311bc8a37854cc0a9783c10abfe295e148f05f2b142a560549c25d6d5d0548c2a3e150b0a8,0xc1a2f3ff5d421b3238247398ecd1ea43155b0565f15572fb86028612cb026e40554c2013c7097133f1398f52188907f20aa78552c0aa39029c637fc504c2a861,0x2e157f094118967855ec2aee01c15730ab784ac2fc103019c156b02ace015530a9383ff1367505189898558c261e42abe27fc52dc0a1d804f2c26ce04d4c83ce,0x98563c2b0e012ff00a5d8143f09f184f3c25047038e08195f12d302b16af7fe27061033fe20be562b0ea82a56102352180a386e42ffce9d00f0be5628149f028,0x6dc2b6615af0ad58a263eaea00d9a1c0e39d07670f5218ad382b2f8ad197de3014b096d817722b3e14a30a3f8514c283613d3097f9401896baa562b3615970ac,0x62847057bc2bd615e70af1812b0be022bbe15db5415d70ae98573c2b9615c70ab3815370a738115c3243860a4192141f009eb84dac1e26ae2e275e15bf0add85,0x8a213db09401c0e31096f8582c0b0fab80b0d81161705f2b0159f5414eb028864284600f2fa90fdf8de4584c2c1e160b0b038580c215ff0afd857dc2be60be5,0x60144f029e60589c2c461447214277bcb8189bb8b9585fd48602ae1bc88aed8563c078ab3814ef0217fc4529ca3e02145ff2e0626e62e5617f52180a98ee4405,0xc057c7722c86163f02c760f0523c858dc2c660be5628577c2b2e053dc0a5f852ac8bcb8189bd8bea430fe379058bc1e28be145b082aff882f958a03c58ac2b2,0xa0b2d8ae2c9e01caf4f185a85cae772b1a8933a39dc62caeacc704473501959dc42ca642c9e100b258591d50ffc1046c04566c0a7d902850ac1f2e0626fe2fa9,0x905c59cc5637c500a9d07a68c2b4fa882820b29859bd3a8f4e1d6038ab8cd8c4779ceeb041042cb612166b0b33aa2a8209d80a67073b0d02cc60164f082cbeae,0x971936848105105ea575087050cacee63858df10847059cc2a82c16117ff5890280612aff8098d83cbcffd711cacbe02cfea8351be363bc2f958a167b00e0b3b,0x848cacef53b111bfa1f428753b2c16931705a3c852bcbb8aad21028142d1641f5c4b8dc3a8f0c40959dd37382d0ea9c7a858f97451c1ad28637c5a0d1e6ff510,0x6ad0b5993c16af0b558ab3e2cfeac6a0b5394e24840c16a30b4f8169b07a2430664603a40c6f8b4bab5513c2a0b8782213d762ad23491ce0a63ab4438537763e,0x1c1ad14637c5b4d1e02ce15457fe9b4554e2d186282e08203f9cad0816cf0975920e305b2c2d8e16c302d6616bf216bb29cc7a38c5adc85a2c2d0e0f4606225d,0x1e0b73ab4487a20c6f8b718bb7f1120500b6f85b6c2c165da120504751097f859ec2dae012ff041230437c2c07115f0164b08115ce29c16cf01e6dea0c3e5dad,0x45742e0e142f542e07832e39ced1dcb58d41113e721e843acc704072b3b8b8185bfc2df616f708282910c5bcc03959dc4710df06a210550a705bbc2dd616a70,0xd4427c055cc2173f0b9da705cdc0b999057172f0b95a733c5c8c2e0e0bff016f30244326063602e4e05c8c2e3e170f02e36459c47a08c5c5d58b8985c3c2e16,0x18e0b858046e0ce0bad843bf382eae10ba985d3c085d2c2e660af391f8842c16017470ba18ed4705c9c0236]) (by decide+kernel)
def s13d7_6:=s13s 56 [0x278958027b4004f0048be02a17fe002f9a005f00809a01013c50fc00a2fb61fb6005f543f00a8be11e3f08f005f001aa5e0015a5ea098bf42617e2502fa2a05f,0x8fc0122780a84ff8009e68013c00a27801b727b6004f00e09e01513c036293c23c013c012893d00bc006a93800569380262780984f88009e88013c006393c05c,0x22404f0c7404f68809e49017c3247e1c63f1931f9ca8fc00fcfdc7e9723facb1fd64]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_6:s13L7 s13d7_6:=s13g7 (s13h 1690 1469 [0x34e02d181713008a46e0a05dac8176708538598cbd00baf840bb1810ef0167c31e80b878042f237f788baf85d3c0b9d902e6611c43bd02cd920484042f2771f1,0x9f0bcda9c1d79f17970bc985e3c242382f16178706fa468d02f06177f0811b10bbd85ddd780ef2194ac173f5440b4e42021793b0b42ee6176f09081b743e8175,0x4432b3b82d585f7c2fb613c115c5f5d505f4c2f9e10be585f1c84072571ce2a9d82f4e28be185efc2f7617b7082f661017af0285eac161717a70014f8a2f4617,0x70c0185ffc1ae879183614600b5e1b045fec5713c4772b11c17f7030c305fcc2fde2561d5e3a9d890d9410417eb5749e210ec28171050a2b8bf3828bf1a5a1e,0x302e118131445d3c6bf652b180f01e17180b084f22863083f7c3e32b3b82d9805bc2aa27ce2287a2e1ef13c22c616a3a82fde17c704aa3ab868073b05dfc5118,0x58b8f8184757283086183f078c1d8b8c1b93c60cc5f5fb8c179158c158bd8c0b8604c304e18230c0f8606c1799e9123017f30be58af2a0ead180e762f5617830,0xe1c230de186b0c3380f59f13eb018630c2380617c0c2d90c2b818530309e40c259063b5cc21986360c65f0f0e591d603c847538a19f58ea02db802cf02017377,0x461ec30ee94c7560c12b3b04dbff88607c810be78c807c40cbfa860b7e117af0bc58a569e0a104881b043ac50c278606d5f7fca0797e2460b7602d300bb80fc5,0x38d8aa278208c538628c20189f0c4d8ecac4278840388625c3126a821290c12b3b01188f0c458621c31062b8aa278338c08c187f083c614d5cb218bf185f4d50,0x16c078217a825667cbd8c638630c317e18bb0316e9c7ff01857572c46300617f705e501cb03c7c657c5ecc1527808c59840315e18ab1d95880703ebca23aac60,0xa70e3fa460b8602d700bd90bdd85e3c0c758639c157c18233e2569e0c718637c310618db21823572825667f1e18bdb804b8c6b8634c2785fa438c18cf0c65806,0xbb08c458640c07a10428c63fc31f6a8c00e3f0e8c180f204601c5704accf817b31c18f70c79863bc14467cac62dd50621c84430c50c2f8609d5cb01a2e858e8e,0x43cb3e2569f50a0788c85818bf089ffa2090835fc7ef1190708c238604d5caf18145f6c5ea5667d3d18e0ea70c33e81d405c7005b6a802fe6e2f7e1793153c18,0x8c201cec4f19270c918191f078c8d8645d5119f2b2888630c908831afc32f4302eaf505f7c5c31b1d4e1467ce3a80b9600b7d51dfdb8be185e5c51913015e886,0x32b619570ca98a2f5e194f0ca58651d4d8ebcf8ca1864fc4fa408c193b0c9b819330943f178b0bc3864bc3256bbc7788f3e56318e0623c572086be8c3f0e0c61,0xb0cc3819830cbf817ff0517cf63232b33e0ba619535444bbf7a0cbd80f0b8cbb865cc2ffe18cf0c658073b2b33e50fae3503f0ad3c196f0cb58659c32c60657c,0x38c0c17063f94750176c0baeec0b8c030e432ae19330337619b70cd9866bc335619a7054be0c668c93d19f4333ea958ccd9070665c332618ef0533e56331e198,0x371467bc33d619e70cf18a74bd1af438fc34319df0ced866fdbfe309619d701e31fe18fb00e765667ca33a6a8339e447bf3abd8e1b18339619c70ce1866fd510,0x340e49e7fe8d01821d5ebbefabc8fdf0c8c67fc309619fb0cff867ec33be19db0ce1865fcabd633ee12cf8cf98c5c7538219f20ea02ef802e754018b7632b619,0xec301619ff0cfdb3e346e45634662f6345e068ac2fdd5e061f8606344e2b80e7630161a230d0f81a1b078c8d8645c67caca22280d0b866cc078d098683c34164,0x85c6344e19ff0cfd8672c338e19830cbd8184f0c0f8606d8b0ea70233e31d405e37605d6018f2195f0c9d8a34a61a4f0d2583c691c334e1a4315e8d1f8bd3c68,0x4561a070cf18673c0cc390cd381a770d39869bc5c54753801bbdbfc179cab1a6b2119eb3e34ce02ef00c98196354193f0d318697c34b61a57737dbe3be7abb8c,0x55866cc0d5386a8c559f4353ea958d4d8fff1a8b0d4b86a4c351e0a0d2d819e715caccfe28319670350606a2c7ff8d418d6f7eaec3858634fe1a7b11a8c695c3,0x65bc35861acf02146b2c67cac6b1c0d4190bb75034beae33d60c4c7537f1fc2305eb01798065c0cb5aa0ca181ac30d4190d5f86aec356e1ab3158d578632180d,0x12b3bd44f116a0a49eab145a8cae5044472bcf835017dc21703d1dc558a703c2f511dc417cd598e09dcac4704072b3b8d638698c345e1a0b0cf78674cfff890c,0x30de294620a9731c7cb959dc180c033e14f1adf01e35b6a8861ac04a8fa752e830f972b3b82ff8066c235ae10235a610c33907d7ebd5d47178c40959dd36211c,0x4b90e3e5cac0fc181c03462c6b5c1510e081f95d41aef0203ebf3eae031025607e3635c60b50671ffc24f18206bac238da01c1a88afd41ae700e278d71840782,0x1e20dff]) (by decide+kernel)
def s13d7_7:=s13s 56 [0x9a2f9a24f2f1a1fb2f0e4d42f9a1c92f8fb8fcfe47f59a3f6bd1f92404fa8809ff1013cd2027864a027871a0278c9a0279caa0278017a0ea027285a02726404f,0x9ff1a17fe122dfca85727d1ffc2812f7c3932f1a4c5f4468be6ae16c4acd16fe1a2dfc3457f868be57a3f40d1f921f9a24573448bf507e6aa16fa0fcd742fb57,0xf83f343fdc3fdd50be82b50be70f50bc70b50bcd8e3f18717fc1872788c8bc4647ff0464]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_7:s13L7 s13d7_7:=s13g7 (s13h 1011 1360 [0xfe0d6184184b0c05817ff07953e72bcfd42e5726bbc6c2c360e02f707e67d3eb06c0d5c46bfc35f60ad3c3f1202313ce1fbf835ee2e0d7983e40f81f968ac42a,0xfe38f972b03ff3461fe5a78d87861bc81b1b01e362ea8809b227f8c3e5eb03ff34603561186b2a836260407d793fc6800c409581f8d8d878619c23825607f39f,0x422b8d99828d978072b3bd7a8c63607e57513ff8d81806cac15c1362364e101f95fffd412b03f04364613c14e07d793fc6363e1025607e36358604078a437fd1,0x6d3c084fd41b4b00e201ccf01ac3206d0c20365ea8368e06e710204106d0d5a2b9406cfc2236768f87870fcc1d7dc6cdc20b83511dc07cd1d6638203959dc2e8,0xd20c1ff011cf18482121b0cf012be34d659f1f27e0c6d9c57cb0f971dc233b8db181b5f00d33816d3127e0c6d6c21b5702158109da78cac6d4c239ffe15c6e70,0x3cc39047530c16223dd87e78c0bec0366106dfc251b7b3a8354c62920c12ee36ee45636e606dbc034f6172b49fa30406d9c36b614a48c41ff3f4626c1b6b22b8,0x959dcec072bd4af85a82772bf511588415c12e57c48046e73ffebd46c172c623b95d41a832a8d8256371606e1c370611c1b1f034fe187f0b97924184a0c9518,0x30826c6ecc375e1bab00d4586e9c86dbc90daf8406dc0374611c1b9f00e0dcda7050d8847a03067041737579798751b9c1b975429dcac1b93020b99abc8dc784,0x88870623c2e7e47f0c1b8707ea479d880de3806f0c81bbf0a6c403882955510c4585cec07a99d3fc60dc1a3e08102ced3738310e551b10dcb86eec038376e188,0xc55c3de41c8232b3bce17b4fa837a61bcb090511c1bdf02050d80837b60456204ab01c1ba715d27a06a3c5041e51d4e32b3b8deb86f4d388ee21bcf0de5a7115,0x6ecc81157b1528c16203dd87e68c0c1c037e437e64f01bdb00deb86f3d506fbc0810806e7c0df590351e280abb90df386f8d530c56223ddc7e70c0c0c037661,0xe01ab70d59804071b01b8b4e0dff86fec038069c1aaf057a886e71cd1ce213f506a7d5ea36037fe115d41a9b00e3658dfd84f9dc0706fbd5c11bf71dcac6f6d5,0xfdd218812b3ba6d0382ea837164369e06c9c0d5f8629c357618a30225e302e81c13228e0786ba4bc60f10e3f1d48305870f751f983030f00e1956381612ee380,0x9e37de9c12b3b8840358641f5effc7]) (by decide+kernel)
def s13d7_8:=s13s 56 [0x2f341a72f124c5f2530bf10917d1122f92b85b2570be25648b6d0917c6d47e36a48bf5aa48bf5a63f0811f969922f287922f12a85b2550ae4aa17eb447f59e3f,0xe5e45709e18f709e2aa3f10b1fb41f8518fc8847e4f63f3fd1fb4984f44d09e256d09e18e3f6818e4fb03f6960be1a23f0d1685f0991fb40992f9c4b42fb4225,0x222227a61fa24c4f6b91fb648fc6047e89344bc8901cbca0a3f5091fa838fd44c31cbca2218]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_8:s13L7 s13d7_8:=s13g7 (s13h 1111 1798 [0xca98b640f1c7751b2be0591f52be16a23bd7eb4e30adf00e38109109a73b2aa03cda70f740710847831faa37388af883a8385ae5677a9d82154ecb43d911dcac,0x8f45210842e8c742df515c6cc73503c12b3b817b9a9420395f95185738afcd413b0a15c07115f01414471b9c29d82772b9cecf4e01c583042881e44615c62b3b,0xdc6a0b1d7a3dbc657c1064b0039e2bb42f5056b63f978fbf689da36cc60396102043a24ea810160c8e01c6d0222be21e84d435d104d44685704b95fa88106c25,0x98fb2bd2c91a9202abe908e1de34dd0ec0180cb6da84874bf321b60cd490457c1cf6da136712193b475db81d7c32be3bc05676557d6fbf2f1b649b6a82e760c6,0x14a45c01a5dce0a2b93339a1a0b51090d847e0a410aa3f2dc11c95838fa7ee19de6a4c28b68c6f4722048f4c2dcc57350f01b763b047ba8c193d1fc2e88f43f9,0x23923a6f350a70b29d5d92a508e551740d0828d061a5fc6390307bb1863b82bad5024dc03cf8194c062e051ffdd7740d299d797147225de515c8214c42056d34,0x44ffd81507b3ed71998cba439ef28ae5762a820c20dcb1eb48f409f4bf6a088329cf1f642ec81f51210314b9232da1f0432e56770aef032b93fc6704afd9c423,0x4de8ba8ebba4392e41f1631e6ce17b9b0e09dcac87109f515467d1208a18880d2e6362875dd01ba23b8c7c58d78e30c7b057b82bcd5024ec03d1aa032d8031b5,0x2cba0890ea240cce8f01e72049bd244bb8a2b104da882e890e71d018256770663080f18b9d4805028aee80c4f0aff159dea2ea3aee90fda09bee418f4440f2da,0x3b8337807bc22d9d042a0faee70fbf18812b3baee54e35e82c3d1c2c62bc8cae39c373c607895e16319d773872213c2c1c08251c0f4e066b0193807acab912ef,0x382567702d44562388ee07c8232eb1f1e31067700fb8b0a2d4a396d040789171b9a313a432ec1f2432e5677067300f9853c0fd9da891818a5cd19760f921972b,0xa81833f807ec59585c10abb8aad261c2abb071f414060d1b1de62e3825d63e046d842582edc5750a208b0d07d773072204acee9b122c314d72b3b826d1618842,0x32ed1f0a340d0601ff082bd2187c6a7659d3a25ce9170c4bb8a2b484b347770f861f5639c8fed3e66916180e36583223b9596bb382567716b5161a2e32eb1c7f,0x4dff65821c90]) (by decide+kernel)
def s13d7_9:=s13s 21 [0x270ee70fe7262dce4c5f0951d84a8fc255316c255317f30ff3262f9c5a62f8fca62f09ea62f26984f443f1e11fb658ff60fd4547e34a3ffc3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13l7_9:s13L7 s13d7_9:=s13g7 (s13h 555 1885 [0x3c11f18c48ebbae3bc072204acee36266843e88c3e312bc9a3bc07788f8b1897061f1a7fbebd7268c90f913c2c3d50254c03d781a2c066604040655c887bcb7,0xe362798e0959de51de923a22dd8c58d195c93c7280cbc865e5cadbb1a7cb6356875cb2487c89e1626a812ae01edc0d26033b0202072ae443de5b88e09dcad9a2,0x422f61f2e3553b25b24904ac502af418aa9d925e6607cee28bd47c88c0697010586548b71a9870abe21c7cb959dea76327a420c12418c70ebbba3e4472204ace,0x80d1250fd7ae5c1930f92f3fe0c31fc058b8257c0f7ea80d3e00d0c08083cab9147f79eea23001c9701ced0f673a81f56cb45020a44bd448ed4c448c304081f1,0x1b159dc1f0c0d4609cea764e8c5b8d112e95e8a1309187e6f21e083e987e80c0723fb2516d0414ea45fa29ed4c1d4488d1180d09d0d3b1a065d1e0831f406231,0x98e886fa900e083858fad1921f1088f3b118747688108f4b75362a88404b8c330685046507e868381c19060b1f0a09634c0d1c0426040882e20a5725461c060b,0x1bfa90698c51c69b418c003987058321c1646a812ce260696059ffdb4eebe880f051063623aefe8f0d1f5e391020f8e06a7159dc6c1131a9db0e91838691e96e,0x9badfa]) (by decide+kernel)
def s13_d_7:=(((s13d7_0++s13d7_1)++(s13d7_2++(s13d7_3++s13d7_4)))++((s13d7_5++s13d7_6)++(s13d7_7++(s13d7_8++s13d7_9))))
theorem s13_l_7:s13L7 s13_d_7:=(LA (LA (LA s13l7_0 s13l7_1) (LA s13l7_2 (LA s13l7_3 s13l7_4))) (LA (LA s13l7_5 s13l7_6) (LA s13l7_7 (LA s13l7_8 s13l7_9))))
def s13_x_7:=toC256 s13_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13_n_7:525=s13_d_7.length:=by decide+kernel
def s13_d_8:=s13s 34 [0x7e18e3fb83f12b1fb41f921fd41ffc1f9a1f8e48fd00bd00fce3c7e005e007f407e207f487e087e35e3f303fc43fe03f5c3e7c3e483e2c3eec3e283e743e3c3e,0x987f307f107e88]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nl:=525) (nx:=s13_x_7) (s13h 1292 46 [0x9ce739ce73ae6779a7f339ce739ce739ce7313f9f799ce739ce739d7333bca7f39ce739ce739ce73989fcf799ce739ce739d739a7fde6739ce739ce75ce7dd3f,0xe7777fae648290953990d2454d44f9249254972610ed44fd1f76a5bef2e91e34530cbd189fca11593de664ce64a7cce75cf799a7f39ce734f9ce739a7f33ef33,0xfba3a4e0cd01cc94f9ccdf4ee27f5ce7399339ce62be8efb528f4d3d04428c9d1972357f3a064c13e739ccae507453513f93bce64a7ce64cc648765ae3bb3a27,0x227352571925d230627e7730067a0eb9ce739ce739f37db2a7a4deccd3e67359d99c9ece75bb535f42107509f185c0ea1a634760d03189fc8abef25f9d40f2e5,0x344c73253c97667713fae67324953365d67d9bde3d2247509d185b8ea1a230eb1d44146df47c69b0d4d44f90674bb3e3daf2afab3bde509fcd6df44a7cc125e8,0xc85739f9264c9a95399347fb13bb7a488d4d07671bb3ddd991c32a79403284750b3196830cf1d43a062063a88e0d26e3538627f22afbce7e673987cf34ab19be,0x3ec7511318978ea28e36faff2ff5cce67713f4f08753e49191941f5cb8227e7713d0b1fbfd739b7edce90a32a47339ce7cdf69cc3a87f8c4687513318a70d651,0xcf31a4a356478d31d9ccee27f5ce73fbcfa4e0cc11a0c3a88f0c4e87503fc5b869851939a957d59d90fe6b4f99a9244412752f44afa3a488d17334609c0310fc,0xa01ce6cd76cb673a89f39cd9bcd4fd7dda5dbbde7d2046548caa1996333c7526326c0ce419ec3444751281b6a28d5c1a4fe508ac9eebb8c131c36c4841643e53,0xfaf27ba4c2b93d4629a89fc9dc924913e66dfe4bb5241bcd92476c365a1eea1bf677432460c9b3a11e324061e7b0d081a4fe508ac9ee908c52703cff5b06c48d,0x891fbf6f464c13e72d4bd4dd8696ecd4ace318a6a27f277099b7f88ba28eafec8edfef4ea2846658ced1a10346869a8ea29831691b003674602da0db9a89f36f,0x1a1a58351c7515e1f6bd8d921a4fe508ac9eed68c13883ee739cddb0d969aea9eaaeb8ec7ed1ee8e90e32206548caa19a833ec62223a8918c4f8615f5546b90d,0x4da15e80b9e97ae7e744ae5e8c3d3f2ba9dd3d521d45a46c30d9d1b743744649289a124bab3b399aecda744f0a7d3a75114324c6540cb519c0340c752632870d,0x38fee30ddd192d25d91b7492e97a27cd4ad0318a6a27f2779a0cf4d753eea20868991a30c6778d121974ac0d6f1b183a8d18c0fe05bae36f39959dc4fd3c9a34,0x68a21a32c694821bc313b067b8d151a4034d06a30d5f1aec32d3f9422b27bb223a91fe1bf815dc1f602cd125d11cd3d4110329523324626632ff578751751b24,0x6de732b3b89fa788d36c8c89fa235c91c3129875ccf19f8346865d3f2ba9dd3d641d45ec633034ff730609e31b72684cc4f0a6853a24e927ab3a4c9dd35f4228,0x31771b1c36ac751c218ef8c05f61f7cd2fdae9f39d0ece713a4c2b9318629a89fcc7f7528ef459d48941a2b068d51a04348065d2d436046cf0ea27f2dfc0b7a4,0x6b442fda8e7a60e8420d14230b918710d061a1e34b469d0d4e1ac0]) s13_cfg s13_l_7 s13_n_7 rfl (by decide+kernel)
def s13_x_8:=toC256 s13_d_8
set_option maxHeartbeats 0 in
theorem s13_n_8:34=s13_d_8.length:=rfl
def s13_d_9:=s13s 1 [31]
set_option maxHeartbeats 0 in
theorem s13_l_9:LevelN true s13_T 9 s13_d_9:=levelStep_fast (nl:=34) (nx:=s13_x_8) (s13h 34 46 [0x1339ce739ce739ce73a924d4926a49209fcf7]) s13_cfg s13_l_8 s13_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 10 := lowSearch s13_B s13_l_9 (by decide +kernel)

def s14_T:Nat:=0x98b098b098b098b0
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s14_B s1_B s1_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s14_B s9_B s9_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,32,0x80,0x800,0x1000,0x8000]
def s14_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 2 2 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (0,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 2 [0x5888c8cb1e26]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 5 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC256 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:2=s14_d_3.length:=rfl
def s14_d_4:=s14s 3 [0xb0b87f8f9e1f]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=2) (nx:=s14_x_3) (s14h 4 5 [95]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC256 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:3=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=3) (nx:=s14_x_4) (s14h 5 5 [73]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x3c803c803c803c8
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,0,8)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x5555555555555555,5,[1,2,3],false):=mkSlice (w:=0) s15_B s0_B s0_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x5555555555555555,5,[1,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[3,6,7,8,9],[0,1,2,4,5,10,11,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[8,64,0x80,0x100,0x200]
def s15_QM:List Nat:=[1,2,4,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_5:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 6 := lowSearch s15_B s15_l_5 (by decide +kernel)

def s16_T:Nat:=0x606060606060606
def s16_R:List Nat:=[0,1,2]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s16_B s1_B s1_L (by decide+kernel)
def s16_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s16_s_0
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,4]
def s16_QM:List Nat:=[1,8,16,32,64,0x80]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 1 1 63 2 6 64 65 0xfff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in3 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [7]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 4 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x1e1e1e1e1e1e1e1e
def s17_R:List Nat:=[0,1,2]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s17_B s1_B s1_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s17_s_0
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,4,8,16]
def s17_QM:List Nat:=[1,32,64,0x80]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 1 1 15 4 4 16 0x1111 0xffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in3 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [7]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 4 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 4 := lowSearch s17_B s17_l_3 (by decide +kernel)

def s18_T:Nat:=0xa9aca9aca9aca9ac
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s18_B s16_B s16_L (by decide+kernel)
theorem s18_s_1:SliceProp true s18_R s18_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s18_B s17_B s17_L (by decide+kernel)
theorem s18_s_2:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f,4,[1,0,3],false):=mkSlice (w:=0) s18_B s2_B s2_L (by decide+kernel)
def s18_Z:List SliceD:=[(0x5555555555555555,4,[1,3,2],false),(0xff00ff00ff00ff00,4,[1,2,0],true),(0xf0f0f0f0f0f0f0f,4,[1,0,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s18_s_0
 · exact s18_s_1
 · exact s18_s_2
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[2,3,5,7,8,11,13,15],[0,1,4,6,9,10,12,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[4,8,32,0x80,0x100,0x800,0x2000,0x8000]
def s18_QM:List Nat:=[1,2,16,64,0x200,0x400,0x1000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (1,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_5:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_5:LevelN true s18_T 5 s18_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s18h 3 6 [44]) s18_cfg (LevelN_nil true s18_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 6 := lowSearch s18_B s18_l_5 (by decide +kernel)

def s19_T:Nat:=0x3a803a803a803a8
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s19_B s17_B s17_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[3,5,7,8,9],[0,1,2,4,6,10,11,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[8,32,0x80,0x100,0x200]
def s19_QM:List Nat:=[1,2,4,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_4:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_4:LevelN true s19_T 4 s19_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 4 [0]) s19_cfg (LevelN_nil true s19_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T:Nat:=0xaadcaadcaadcaadc
def s20_R:List Nat:=[0,1,2,3]
def s20_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,0,4),(3,1,9)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s20_B s8_B s8_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[2,3,4,6,7,9,11,13,15],[0,1,5,8,10,12,14])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[4,8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s20_QM:List Nat:=[1,2,32,0x100,0x400,0x1000,0x4000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in4 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_4:=s20s 1 [15]
set_option maxHeartbeats 0 in
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 5 := lowSearch s20_B s20_l_4 (by decide +kernel)

def s21_T:Nat:=0x6ee06ee06ee06ee
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,3,11)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s16_B s16_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s21_s_0
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,5,6,7,9,10],[0,4,8,11,12,13,14,15])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400]
def s21_QM:List Nat:=[1,16,0x100,0x800,0x1000,0x2000,0x4000,0x8000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 5 := lowSearch s21_B s21_l_4 (by decide +kernel)

def s22_T:Nat:=0xa8eea8eea8eea8ee
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,1,9)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s22_B s3_B s3_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,11,13,15],[0,4,8,9,10,12,14])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4,8,32,64,0x80,0x800,0x2000,0x8000]
def s22_QM:List Nat:=[1,16,0x100,0x200,0x400,0x1000,0x4000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [15]
set_option maxHeartbeats 0 in
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T:Nat:=0xa9acfd44a9acfd44
def s23_R:List Nat:=[0,1,2,3,4]
def s23_E:List (Nat×Nat×Nat):=[(0,2,3),(1,0,2),(2,9,13),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x3300000033000000,3,[0,2],true):=mkSlice (w:=24) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_2:SliceProp true s23_R s23_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_3:SliceProp true s23_R s23_T (0xc000c000c000c0,3,[0,4],true):=mkSlice (w:=6) s23_B s1_B s1_L (by decide+kernel)
theorem s23_s_4:SliceProp true s23_R s23_T (0xc0c0c0c0c0c0c0c,5,[3,4,0],true):=mkSlice (w:=2) s23_B s0_B s0_L (by decide+kernel)
theorem s23_s_5:SliceProp true s23_R s23_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s23_B s4_B s4_L (by decide+kernel)
theorem s23_s_6:SliceProp true s23_R s23_T (0x5555000055550000,4,[1,3,2],false):=mkSlice (w:=16) s23_B s16_B s16_L (by decide+kernel)
theorem s23_s_7:SliceProp true s23_R s23_T (0x3300330033003300,4,[4,0,2],true):=mkSlice (w:=8) s23_B s5_B s5_L (by decide+kernel)
theorem s23_s_8:SliceProp true s23_R s23_T (0x3333333333333333,6,[2,0,3,4],false):=mkSlice (w:=0) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_9:SliceProp true s23_R s23_T (0xff00ff00ff00ff,6,[4,0,1,2],false):=mkSlice (w:=0) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_10:SliceProp true s23_R s23_T (0x5555555555555555,5,[1,3,2,4],false):=mkSlice (w:=0) s23_B s21_B s21_L (by decide+kernel)
theorem s23_s_11:SliceProp true s23_R s23_T (0xf0f00000f0f,4,[1,3,0],false):=mkSlice (w:=0) s23_B s3_B s3_L (by decide+kernel)
theorem s23_s_12:SliceProp true s23_R s23_T (0xcc00cc00cc00cc,4,[2,0,4],true):=mkSlice (w:=2) s23_B s5_B s5_L (by decide+kernel)
theorem s23_s_13:SliceProp true s23_R s23_T (0xf000f000f000f0,4,[0,4,1],false):=mkSlice (w:=4) s23_B s7_B s7_L (by decide+kernel)
theorem s23_s_14:SliceProp true s23_R s23_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s23_B s18_B s18_L (by decide+kernel)
theorem s23_s_15:SliceProp true s23_R s23_T (0xffff0000ffff,5,[3,1,2,0],false):=mkSlice (w:=0) s23_B s22_B s22_L (by decide+kernel)
theorem s23_s_16:SliceProp true s23_R s23_T (0xc0c0c0c0c0c0c0c0,4,[4,3,0],true):=mkSlice (w:=6) s23_B s8_B s8_L (by decide+kernel)
theorem s23_s_17:SliceProp true s23_R s23_T (0xff00ff00ff00ff00,5,[4,1,2,0],true):=mkSlice (w:=8) s23_B s19_B s19_L (by decide+kernel)
theorem s23_s_18:SliceProp true s23_R s23_T (0xf000f000f000f00,4,[4,0,1],true):=mkSlice (w:=8) s23_B s5_B s5_L (by decide+kernel)
theorem s23_s_19:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false):=mkSlice (w:=4) s23_B s20_B s20_L (by decide+kernel)
theorem s23_s_20:SliceProp true s23_R s23_T (0xf0f0f0f0f0f0f0f,7,[1,0,3,4],false):=mkSlice (w:=0) s23_B s6_B s6_L (by decide+kernel)
theorem s23_s_21:SliceProp true s23_R s23_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s23_B s9_B s9_L (by decide+kernel)
theorem s23_s_22:SliceProp true s23_R s23_T (0xff000000ff0000,3,[0,1,2],false):=mkSlice (w:=16) s23_B s9_B s9_L (by decide+kernel)
theorem s23_s_23:SliceProp true s23_R s23_T (0xcccccccccccccccc,6,[2,4,3,0],true):=mkSlice (w:=2) s23_B s15_B s15_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x3300000033000000,3,[0,2],true),(0x505000005050000,3,[1,3],false),(0xf0000000f000000,3,[0,1],true),(0xc000c000c000c0,3,[0,4],true),(0xc0c0c0c0c0c0c0c,5,[3,4,0],true),(0x505050505050505,4,[1,3,4],false),(0x5555000055550000,4,[1,3,2],false),(0x3300330033003300,4,[4,0,2],true),(0x3333333333333333,6,[2,0,3,4],false),(0xff00ff00ff00ff,6,[4,0,1,2],false),(0x5555555555555555,5,[1,3,2,4],false),(0xf0f00000f0f,4,[1,3,0],false),(0xcc00cc00cc00cc,4,[2,0,4],true),(0xf000f000f000f0,4,[0,4,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xffff0000ffff,5,[3,1,2,0],false),(0xc0c0c0c0c0c0c0c0,4,[4,3,0],true),(0xff00ff00ff00ff00,5,[4,1,2,0],true),(0xf000f000f000f00,4,[4,0,1],true),(0xf0f0f0f0f0f0f0f0,5,[0,3,1,4],false),(0xf0f0f0f0f0f0f0f,7,[1,0,3,4],false),(0x3030303030303030,3,[0,3,4],false),(0xff000000ff0000,3,[0,1,2],false),(0xcccccccccccccccc,6,[2,4,3,0],true)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
 · exact s23_s_2
 · exact s23_s_3
 · exact s23_s_4
 · exact s23_s_5
 · exact s23_s_6
 · exact s23_s_7
 · exact s23_s_8
 · exact s23_s_9
 · exact s23_s_10
 · exact s23_s_11
 · exact s23_s_12
 · exact s23_s_13
 · exact s23_s_14
 · exact s23_s_15
 · exact s23_s_16
 · exact s23_s_17
 · exact s23_s_18
 · exact s23_s_19
 · exact s23_s_20
 · exact s23_s_21
 · exact s23_s_22
 · exact s23_s_23
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(9,[(0,0,1)]),(21,[]),(22,[]),(20,[(3,1,2)]),(23,[(2,1,3)]),(23,[(1,1,3)]),(23,[(0,1,3)]),(9,[(2,0,1)]),(23,[(3,1,3)]),(4,[(1,0,2)]),(4,[(2,0,2)]),(8,[(0,0,1)]),(23,[(2,1,3),(3,1,3)]),(8,[(0,0,3)])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[2,6,8,10,11,12,13,14,15,18,19,21,23,24,27,29,31],[0,1,3,4,5,7,9,16,17,20,22,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[4,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x40000,0x80000,0x200000,0x800000,0x1000000,0x8000000,0x20000000,0x80000000]
def s23_QM:List Nat:=[1,2,8,16,32,0x80,0x200,0x10000,0x20000,0x100000,0x400000,0x2000000,0x4000000,0x10000000,0x40000000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 35 35 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (24,8) else (16,8)) else (bif bt v 7 then (6,8) else (4,8))) else (bif bt v 6 then (23,7) else (15,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (3,7)) else (65543,6))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (17,6)) else (bif bt v 5 then (12,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65541,5)) else (bif bt v 4 then (18,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65539,4)) else (bif bt v 3 then (65538,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s23s:=Packed.states g_in5 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_5:=s23s 32 [0x35c6e7c32ada26e6428ef8d6c9b3cb6cab6cb6d9e3f7cb8654dcc9f2e358c4be5c6e5175c4f7c32a182765030c11913aa0d86095eb6437c9e1bf5ae4f6cd5c4f,0xcaba4b75cec8b6cab94b628ea3a5b655c65b51d51b2dd708feb7c7e1bf5ba4f403397279cb86fa8c9ace5d464b627a46a5e6d55c32a6e64c5a5b64cc65b1896d,0]
set_option maxHeartbeats 0 in
theorem s23_l_5:LevelN true s23_T 5 s23_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s23h 17 38 [0x1960c2e11b08]) s23_cfg (LevelN_nil true s23_T 4) rfl rfl (by decide+kernel)
def s23_x_5:=toC256 s23_d_5
set_option maxHeartbeats 0 in
theorem s23_n_5:32=s23_d_5.length:=rfl
abbrev s23L6:=LevelN true s23_T 6
theorem s23g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s23_T 5 35 35 32 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s23_PM s23_QM s23_C16 s23_K16 s23_t.perms s23_x_5 Wp hs=true):s23L6 Wp:=levelStep_fast (nl:=32) (nx:=s23_x_5) hs s23_cfg s23_l_5 s23_n_5 rfl h
def s23d6_0:=s23s 56 [0xfc4e831cf2182e8ae24ee89f8876dd1e46e5215ebbc7ed9a3f0e913d2fd768fc3a572637874ae257375758fc7f5b5c9e3961d2575231fa908fd07c7aa3e1d259,0xae39690ae3fa24a4f0df384fb011f89e8fc72c6ea037c9f5fe3f5046a5fafd1fd7d8fc41c6ea041caedb2a08f5f23faf71fd7a8debcc6f5e22fc4a4a5b50f745,0x13e5c6f7c342182775037c182777c18220ef49f0609dc72f115c7f472c8e396b88e396b89e396182570c11912b8e5b6e95d4047ed9215cb5d217ec0c7e91b6c]
set_option maxHeartbeats 0 in
theorem s23l6_0:s23L6 s23d6_0:=s23g6 (s23h 155 38 [0x9602bca62620ad4df72214184a4c644e5af249cb04087782096649054f730c983636e23148b298e4c20c86441966933c88329918166011910ad440d138910b18,0x104054da60b0]) (by decide+kernel)
def s23d6_1:=s23s 56 [0x38fc7f437c9ed4e3f14f7c5f4c17c5f7c32a5e7c32a5f41b1fbe41b2fb27c5b64f8be312f8bc312f8bea2e3f5177c5f6a51fd828bdf2ea06f7cb841be93e5c6f,0x5112de22812d86fa02691aa62fd8891a97c8d6c3cbe46b61a5fb0b2352f8a7ae2fae1952f2e1952fb25c5b64b8be312b8bc312b8be1be4ae4fb091fa93ae27d8,0x192d72fd8b8fdb54654be32ada25f6428e5b64a365b64a3a5b51b1f8c4d8a97c625b4cbe33e3fc427a5f4c91fa0186f93c37ec4c9e72e1be4f881be4f3971fe2,11]
set_option maxHeartbeats 0 in
theorem s23l6_1:s23L6 s23d6_1:=s23g6 (s23h 278 47 [0x5a185ce572b070acd53321759375889ee14d190be849b1ed378c99655cad0a2c3e4d052d14b44c14588bff070a9885632097fe4bc7fa0c1ac35ffede2db82253,0x571a61ddc4e66a586537a5d109a4d14b645a59247f37a408563e4c1796c4d0b02f3e0a12e8efc77504c1fcdfb9b1a7126a61259308304d081ed539a37a183139,0x217eef19307f564c8ecc6425b8d7ebd92d0d6262c9784560af58273]) (by decide+kernel)
def s23d6_2:=s23s 14 [0x27b6525f13db272fd928fec8c7cdbe3e6df1fd9094097ca05b04bf63e3f4f31f96b922f96bd8e97cb5ec6cbe5aea325f]
set_option maxHeartbeats 0 in
theorem s23l6_2:s23L6 s23d6_2:=s23g6 (s23h 46 38 [0x320d6b4a6494482444d29ee236f41b1390b9c998]) (by decide+kernel)
def s23_d_6:=(s23d6_0++(s23d6_1++s23d6_2))
theorem s23_l_6:s23L6 s23_d_6:=(LA s23l6_0 (LA s23l6_1 s23l6_2))
def s23_x_6:=toC256 s23_d_6
set_option maxHeartbeats 0 in
theorem s23_n_6:126=s23_d_6.length:=by decide+kernel
abbrev s23L7:=LevelN true s23_T 7
theorem s23g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s23_T 6 35 35 126 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s23_PM s23_QM s23_C16 s23_K16 s23_t.perms s23_x_6 Wp hs=true):s23L7 Wp:=levelStep_fast (nl:=126) (nx:=s23_x_6) hs s23_cfg s23_l_6 s23_n_6 rfl h
def s23d7_0:=s23s 56 [0x5f741fe5db2b1f8d48fc3a5317e207497db5c7ea523f0e95c5f0e92572f8fe87497c3a5f17c3a4e17d407497cf122f9e485f0e93c5d4171f8618fd47c76a3e3f,0xa4a3f6e11fd968fc76c017f10ed96d40ed97c76c63cb6e831cbee8917f13a2eae745f7ce8be91d17cb3a2fba18f2f8edba2f9c68fc6e47e8da3f0ff4c5f501fe,0x49c5e24e3f6d917861f9c1f8c7a62f8638c796c00c797d40c797ecdc7f66a3fb331fd988fc76d317ecbc7e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s23l7_0:s23L7 s23d7_0:=s23g7 (s23h 532 38 [0x12788e8b960b512884601dc40dac1786341e460112dab07dc42ff1081118a41c1221022740ea639120db985816e23565209b705608ce44236e20421658707298,0x464b58c8917e9418c82922c124c46530310a3131181e044d64139256d252c72620930c986435a82180440c054bf0709118bf1783c824c90b1ad1fc081e68c726,0x9884615a48b8e0f6a98de526041f71021a2f248908c09440f8056d220c12232890611605921c90247d28325a2931ba324889a8963904a49594884a12d4487b70,0x2fd1394b3e524c645304a6517465a74223192442de1265044a5f8b80cc18c5fa83bce4421dd8a499b71138e5932c8b732532889f038]) (by decide+kernel)
def s23d7_1:=s23s 56 [0xc90be9095cbe3fa90bef9217c4947f68a3fc470be90e15ed0c7f6823f503fb3f1fd9e8fecec7ea2615e2282bd9c8fd4622fa85c5f50f8bea0e15c0162fa82c57,0xfbe105fa4f8be09f17df182fe27c5f1fd7c4f5c3f7cb89e182377c182577c1825f1cb1b8e58fc72df15c72df17db8c7ef8644bedbaf8bf11215d2202f80485f5,0xb895c9ea4e3f6e51fbe1fb6d8fc7f5313d4ac76a563f1fdc45f7c48bff1f17df502]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s23l7_1:s23L7 s23d7_1:=s23g7 (s23h 582 64 [0xc7d425cf731310945fb810441ddc14086081cc523ae72905612211824ca2105a9bcc920c4990202089d1b7100ad832269223448294e1222709113090544625ec,0xee2308dfe604249c162910db440941db8225308206a09976848943e6262ed431d40b148952d9e88b0fe31d3288b1138ad96ee2102247d0b75453e16f30b0a42,0xe52ec6830f541990e8ca092b09a894c6f6cb758ba989df826d3e4e4ac3e6ffc9eb2c37fe22c48fa1d682090456252f7166e10acc14b510938ac0d60856010930,0x68a3bb1842378c82816dce59cbc8b7b924ff05eb3d78a686505184c4cdcbdee62f60b6f5a306ee56a59dd8ebff4196e6c127f048104890c37ec2ff4bd2bbb83,0x45d0591d042131498329d0ab411812682053a6fdc42510619304820252dd6741a487ffe8]) (by decide+kernel)
def s23d7_2:=s23s 56 [0x8bc37c5e1be3f3f11fe20c72dfcc45bc480bb8841748d47eb2e3f5c989f11713d7122ffc5c5f5d40beb8417e92e2f825c5f5c60bf89717ed1c7edce3fc44ae5f,0xfed2c7f6923f0048bed87e11e3f6e91f96b8fc46c7e8463f4211f9b78fc92c7e20a3f14f1f9248fc6547e3563f0871fb21db21f8ff8fc6247f89317e2622f9b2,0x1fc8fed3c7f69a3f0e31f9ca8ece547e83a3f50b1f9fb8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s23l7_2:s23L7 s23d7_2:=s23g7 (s23h 659 115 [0xea3468c989a4b9a1cd39a18424d4c7376121ad0ca4d13047fb6674dba69dd97d461dc0a712237849bf6155d4bd2dfb634a4de20663932822dcc0d2d507840e60,0x930c8834cd183e1103ee0861048ca0da4c850944ef41a013f9882841e50f832733e83821e53797354d375632889e64c46510c883798bfab08c914894dfb86f4d,0x288c6532054c44096e15d2da25d4da205ab4c126d6b4411fbf707710398077040d63f83292ff0317dc4232d3dd83a7f73180985e06b506090434a6e592833463,0x1844d6e6402920cca612dcdb73022618d12ee29262a0619d35a27d51bb8b1b02a63b8b1944a2511945bf0493510229c31a28d0104c626a60bee4fa2650794421,0x46043b8b83421211842066191094460425119e4c1221298e44a2300d43e08248f15ef31499021149d40d64df94425119440e0d3048d3e7107fe8ec82645d4873,0x49914894]) (by decide+kernel)
def s23d7_3:=s23s 35 [0x7e987ed923fb551fda98fd4247ea263f5111f9108fed447edd63f8848ae18e48b636a3f2d31fa878fdb1c7e2323ff930af13e15ca047ff0a04be7263ff87265f,0x4a8fc7e47e3f298be27a3f13d4c5f6cb1fdae8fed6c7ea2a3b5151fdac8fed5c]
set_option maxHeartbeats 0 in
theorem s23l7_3:s23L7 s23d7_3:=s23g7 (s23h 322 156 [0x32894db8944601a10c97e87f30ba3651783de03918244a230232dcd1a6c94409b06524da41949908c10479bd46e858402a622048c210810c884a231c88200fdc,0x3081230f47e811e25cf09a21cfdc4a71d12d3120930c894e9446275128824c2128830c99644a61930b88b5a08c1bc1059d537b48846042eb2251183da2e61239,0x18594c4e2511945bc64b7a089e3c17a98cea46527]) (by decide+kernel)
def s23_d_7:=((s23d7_0++s23d7_1)++(s23d7_2++s23d7_3))
theorem s23_l_7:s23L7 s23_d_7:=(LA (LA s23l7_0 s23l7_1) (LA s23l7_2 s23l7_3))
def s23_x_7:=toC256 s23_d_7
set_option maxHeartbeats 0 in
theorem s23_n_7:203=s23_d_7.length:=by decide+kernel
def s23_d_8:=s23s 32 [0x10fc31c7e2563f243ff83f1c91fa01f9c78fc00fe80fc40fe90fc10fcc0ff10fd70fc95c7e3fa3f7c3f483f383f503f2c3f18f1f8ed8fdd0fc3fc7e1d23f3c3f,0x130fe60fe20fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem s23_l_8:LevelN true s23_T 8 s23_d_8:=levelStep_fast (nl:=203) (nx:=s23_x_7) (s23h 959 38 [0x4e1aef87e22103071082106f90bc080a30a15fb6fa3bcab117271108e0c5191f87c566ec5c9c4639bc2fb2737bd9f0192c75e0e31f8283516ec5c9c55f5b1d0c,0x8b0840c1c16c10415cf4b2da92eb2dc120df9f83aae8734fd0dd82b8841c18ce0e437d13746ff241855f3178a68c545e56886dfe72fc2c4f750e0c130a8b8e36,0x537609b27a6f73827d1150886238b82836070a04b7b35e07fababb4fc5d11710838345ce812dc4284c5a9c33ed1517dcad05f4721283c39382a2e3b45dac40be,0x36b2cb68861a874f891a223230f0f35c244fdc420e10ea230f17e3d21cf27110838315c1271d97d0441e3c0e08495af0b0d6ee5cd536a4f7bd92c5c496a2d81b,0x386752ddd8f71630febf04e22e8bfb78ae8a74c0fe3d8e94c8a68a34cfef20c7de0571d93ef65af965f4feb6d83a7f7636ee8c410da9b7bd86b5cb6a4d6db537,0x79f80c9c4bfbd8e24e0b88c52118533025b9e85c44e261ca4e56ac1ba77a68f638247f57b3d108b83dcf8b53d04e395d0eeaf63a14c785fa117063b1c5f0e439,0xc287024645b5271a699f3356248f1958788b97c1c1ee7c2a2e3bc13df17a103072faad19691b77f74833f7b8b190be10298bf03938ec7b70c53d2f926a2a6980,0x9d370f575b767ffbb8579e2e21bc79845e0e0f60d3dce0b190bbaf0299961c689fcdb3d1127df264f0fc65ac49c5c40c1f091e789147824e5f46183a40ae2908,0x64241242d9da60d4848983ca03f796a79747938ba0de8ef425060fb214fd9007ae6c18ddccb4f8853d1fa5e7ce23d7108383dce8b27d97c4b16534d13c781c33,1]) s23_cfg s23_l_7 s23_n_7 rfl (by decide+kernel)
def s23_x_8:=toC256 s23_d_8
set_option maxHeartbeats 0 in
theorem s23_n_8:32=s23_d_8.length:=rfl
def s23_d_9:=s23s 1 [31]
set_option maxHeartbeats 0 in
theorem s23_l_9:LevelN true s23_T 9 s23_d_9:=levelStep_fast (nl:=32) (nx:=s23_x_8) (s23h 17 38 [0x6f7bdef7bdef7bdef77f7b]) s23_cfg s23_l_8 s23_n_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 10 := lowSearch s23_B s23_l_9 (by decide +kernel)

def s24_T:Nat:=0x2828282828282828
def s24_R:List Nat:=[0,1,2]
def s24_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s24_B s1_B s1_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[8,32]
def s24_QM:List Nat:=[1,2,4,16,64,0x80]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 1 63 2 6 64 65 0xfff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in3 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [7]
set_option maxHeartbeats 0 in
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 4 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T:Nat:=0x2c802c802c802c8
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s25_B s8_B s8_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s25_B s24_B s24_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[8,64,0x80,0x200]
def s25_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65541,4) else (65537,4)) else (65539,3)) else (0,2)) else (65544,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_3:=s25s 5 [0x1404128488d8d58f321b1ff1e]
set_option maxHeartbeats 0 in
theorem s25_l_3:LevelN true s25_T 3 s25_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 5 [0]) s25_cfg (LevelN_nil true s25_T 2) rfl rfl (by decide+kernel)
def s25_x_3:=toC256 s25_d_3
set_option maxHeartbeats 0 in
theorem s25_n_3:5=s25_d_3.length:=rfl
def s25_d_4:=s25s 4 [0xa03e207e90f821f]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=5) (nx:=s25_x_3) (s25h 6 5 [0x3cba]) s25_cfg s25_l_3 s25_n_3 rfl (by decide+kernel)
def s25_x_4:=toC256 s25_d_4
set_option maxHeartbeats 0 in
theorem s25_n_4:4=s25_d_4.length:=rfl
def s25_d_5:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nl:=4) (nx:=s25_x_4) (s25h 4 5 [13]) s25_cfg s25_l_4 s25_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 6 := lowSearch s25_B s25_l_5 (by decide +kernel)

def s26_T:Nat:=0xaad8aad8aad8aad8
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f0,4,[3,1,0],true):=mkSlice (w:=4) s26_B s8_B s8_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[3,1,0],true)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[3,4,6,7,9,11,13,15],[0,1,2,5,8,10,12,14])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[8,16,64,0x80,0x200,0x800,0x2000,0x8000]
def s26_QM:List Nat:=[1,2,4,32,0x100,0x400,0x1000,0x4000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 4 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0x28a028a028a028a
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,0x80,0x200]
def s27_QM:List Nat:=[1,4,16,32,64,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 3 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T:Nat:=0x1af2b2001af2b2
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,6,14),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x88008800880088,3,[2,4],false):=mkSlice (w:=3) s28_B s1_B s1_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x3333000033330000,4,[0,2,3],false):=mkSlice (w:=16) s28_B s16_B s16_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0xff000000ff,4,[0,2,1],false):=mkSlice (w:=0) s28_B s3_B s3_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xff000000ff0000,4,[0,1,2],false):=mkSlice (w:=16) s28_B s8_B s8_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0x5050505050505050,3,[4,1,3],true):=mkSlice (w:=4) s28_B s9_B s9_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s28_B s8_B s8_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s28_B s21_B s21_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0xaa00aa00aa00aa,4,[2,4,1],true):=mkSlice (w:=1) s28_B s7_B s7_L (by decide+kernel)
theorem s28_s_8:SliceProp true s28_R s28_T (0x33003300330033,4,[0,2,4],false):=mkSlice (w:=0) s28_B s4_B s4_L (by decide+kernel)
theorem s28_s_9:SliceProp true s28_R s28_T (0xa0a0a0a0a0a0a0a,3,[3,1,4],true):=mkSlice (w:=1) s28_B s9_B s9_L (by decide+kernel)
theorem s28_s_10:SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,5,[4,3,1,2],true):=mkSlice (w:=1) s28_B s26_B s26_L (by decide+kernel)
theorem s28_s_11:SliceProp true s28_R s28_T (0x5555555555555555,4,[2,3,1,4],false):=mkSlice (w:=0) s28_B s27_B s27_L (by decide+kernel)
theorem s28_s_12:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false):=mkSlice (w:=0) s28_B s27_B s27_L (by decide+kernel)
theorem s28_s_13:SliceProp true s28_R s28_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s28_B s25_B s25_L (by decide+kernel)
theorem s28_s_14:SliceProp true s28_R s28_T (0xff00ff00ff00ff,7,[0,1,2,4],false):=mkSlice (w:=0) s28_B s10_B s10_L (by decide+kernel)
theorem s28_s_15:SliceProp true s28_R s28_T (0xf000f000f000f0,3,[4,1,0],true):=mkSlice (w:=4) s28_B s9_B s9_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x88008800880088,3,[2,4],false),(0x3333000033330000,4,[0,2,3],false),(0xff000000ff,4,[0,2,1],false),(0xff000000ff0000,4,[0,1,2],false),(0x5050505050505050,3,[4,1,3],true),(0x8888888888888888,4,[2,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xaa00aa00aa00aa,4,[2,4,1],true),(0x33003300330033,4,[0,2,4],false),(0xa0a0a0a0a0a0a0a,3,[3,1,4],true),(0xaaaaaaaaaaaaaaaa,5,[4,3,1,2],true),(0x5555555555555555,4,[2,3,1,4],false),(0xf0f0f0f0f0f0f0f,4,[0,4,1,3],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff,7,[0,1,2,4],false),(0xf000f000f000f0,3,[4,1,0],true)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
 · exact s28_s_6
 · exact s28_s_7
 · exact s28_s_8
 · exact s28_s_9
 · exact s28_s_10
 · exact s28_s_11
 · exact s28_s_12
 · exact s28_s_13
 · exact s28_s_14
 · exact s28_s_15
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[(2,0,2)]),(14,[]),(14,[(0,0,2)]),(15,[]),(14,[(0,0,2),(3,4,1)]),(13,[(3,1,3)]),(13,[(0,1,3)])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,4,5,7,9,12,13,14,15,17,19,20],[0,2,3,6,8,10,11,16,18,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,16,32,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000]
def s28_QM:List Nat:=[1,4,8,64,0x100,0x400,0x800,0x10000,0x40000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 21 21 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (20,8) else (18,8)) else (26,7)) else (bif bt v 6 then (19,7) else (17,7))) else (bif bt v 5 then (bif bt v 6 then (11,7) else (5,7)) else (65540,6))) else (bif bt v 4 then (bif bt v 5 then (65539,6) else (16,6)) else (bif bt v 5 then (15,6) else (6,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65542,5)) else (bif bt v 4 then (65541,5) else (65538,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (14,5) else (12,5)) else (7,4)) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s28s:=Packed.states g_in5 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_4:=s28s 2 [0x1bb6d848e2f36be55]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 24 [0]) s28_cfg (LevelN_nil true s28_T 3) rfl rfl (by decide+kernel)
def s28_x_4:=toC256 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:2=s28_d_4.length:=rfl
def s28_d_5:=s28s 24 [0x36ca57b631792b8bca4795c5e5015c5e4015c5e4d84ae2f2bf2571791db2b0bcea2ba968bc95f5602e8bce02a8bce02b99dea2ea9699d9745e4cecaa2f231e56,0x6ed1bb618bedb46e3e23fb6b1fdb48f85e6d9cae2f]
set_option maxHeartbeats 0 in
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nl:=2) (nx:=s28_x_4) (s28h 15 24 [0x39567277b3af5567]) s28_cfg s28_l_4 s28_n_4 rfl (by decide+kernel)
def s28_x_5:=toC256 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5:24=s28_d_5.length:=rfl
def s28_d_6:=s28s 49 [0x8f463d017c00c797fb0c797adbc5ea4a2f6e11ba378f4a202f80285f1db285e29a8bea5a50be2f2371792857c03d2980ba53017cceca174a0c797836c7e8da3f,0xe3f2211bb758fc4ada13edd47e3263f3951fa0e8fd50fc23c7edd23f1c71faca8ffc0fdb9c7ed095c9ea4e37b731fb728fd4ac7f6e23f7d709e3be3f6e31f8c8,0x2838f544c7e18f709f6e]
set_option maxHeartbeats 0 in
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nl:=24) (nx:=s28_x_5) (s28h 289 24 [0x2536eb44a1d693814d4102b41e7b75a4ca3cc44e4266159d4cee7d317cfaa63fdec4625bd88690c99955d80cca62cc69f76f018940e0bcd49e6c2211d3ff3a8c,0xec240ab02e1cc08eee14ddc56a3c3d6f10d05ffb8940f4bb8b7c21b84a789416e744624d018902134103a218a3986ee20dba32c3a80c510902a2184f3084b806,0x2ca78729e1e81a13426]) s28_cfg s28_l_5 s28_n_5 rfl (by decide+kernel)
def s28_x_6:=toC256 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6:49=s28_d_6.length:=rfl
def s28_d_7:=s28s 18 [0x31c7f707e2563f683f403f003f303fe03f5c3f2571f8fe8fdf0ffb0fc63c7e3b63f283f743f3c3f]
set_option maxHeartbeats 0 in
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nl:=49) (nx:=s28_x_6) (s28h 292 24 [0x9ca66117cfa01896d3ac5c091f1138b7e0b6461f2fe9f109bb17dff42385793205687c5c94efa01996d02c51a831ff49a5a221caf9f77c2b62e760f9e80cda0c,0xf19ad88ea1443152c30ae6349b0a566420a2f1b58b98ec062d841617593cc64651737813c42e6f0d9ab92188ecc285a543f9db16e6f70e44310a8d8721710205,0x29e3c592ca32581c97082284155a69847708fe2]) s28_cfg s28_l_6 s28_n_6 rfl (by decide+kernel)
def s28_x_7:=toC256 s28_d_7
set_option maxHeartbeats 0 in
theorem s28_n_7:18=s28_d_7.length:=rfl
def s28_d_8:=s28s 1 [31]
set_option maxHeartbeats 0 in
theorem s28_l_8:LevelN true s28_T 8 s28_d_8:=levelStep_fast (nl:=18) (nx:=s28_x_7) (s28h 18 24 [0x37b08421dedfcef6b9]) s28_cfg s28_l_7 s28_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 9 := lowSearch s28_B s28_l_8 (by decide +kernel)

def s29_T:Nat:=0x8380838083808380
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xff00ff00ff00ff00,4,[1,2,0],true):=mkSlice (w:=8) s29_B s4_B s4_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[1,2,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[7,8,9,15],[0,1,2,3,4,5,6,10,11,12,13,14])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[0x80,0x100,0x200,0x8000]
def s29_QM:List Nat:=[1,2,4,8,16,32,64,0x400,0x800,0x1000,0x2000,0x4000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_4:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 4 [0]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 5 := lowSearch s29_B s29_l_4 (by decide +kernel)

def s30_T:Nat:=0x1a001a001a001a
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s30_B s8_B s8_L (by decide+kernel)
def s30_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,3,4],[0,2,5,6,7,8,9,10,11,12,13,14,15])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16]
def s30_QM:List Nat:=[1,4,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in4 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_4:=s30s 1 [15]
set_option maxHeartbeats 0 in
theorem s30_l_4:LevelN true s30_T 4 s30_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T:Nat:=0x1efe1efe1efe1efe
def s31_R:List Nat:=[0,1,2,3]
def s31_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,5,13)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s31_B s17_B s17_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s31_s_0
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12],[0,8,13,14,15])
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s31_QM:List Nat:=[1,0x100,0x2000,0x4000,0x8000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s31s:=Packed.states g_in4 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_4:=s31s 1 [15]
set_option maxHeartbeats 0 in
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s31h 0 4 [0]) s31_cfg (LevelN_nil true s31_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 5 := lowSearch s31_B s31_l_4 (by decide +kernel)

def s32_T:Nat:=0xa8aca8aca8aca8ac
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
def s32_Z:List SliceD:=[]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=fun _ h=>by cases h
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide)) (by decide+kernel)
def s32_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s32_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_3:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_3:LevelN true s32_T 3 s32_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 3 [0]) s32_cfg (LevelN_nil true s32_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 4 := lowSearch s32_B s32_l_3 (by decide +kernel)

def s33_T:Nat:=0x888388f0888388f0
def s33_R:List Nat:=[0,1,2,3,4]
def s33_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0x22002200220022,3,[2,4],false):=mkSlice (w:=1) s33_B s1_B s1_L (by decide+kernel)
theorem s33_s_1:SliceProp true s33_R s33_T (0x3333333333333333,4,[2,4,3],false):=mkSlice (w:=0) s33_B s16_B s16_L (by decide+kernel)
theorem s33_s_2:SliceProp true s33_R s33_T (0xf0f00000f0f0000,4,[1,3,0],true):=mkSlice (w:=16) s33_B s4_B s4_L (by decide+kernel)
theorem s33_s_3:SliceProp true s33_R s33_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s33_B s18_B s18_L (by decide+kernel)
theorem s33_s_4:SliceProp true s33_R s33_T (0xa0a00000a0a0000,3,[1,3],true):=mkSlice (w:=17) s33_B s1_B s1_L (by decide+kernel)
theorem s33_s_5:SliceProp true s33_R s33_T (0x55005500550055,4,[2,1,4],false):=mkSlice (w:=0) s33_B s8_B s8_L (by decide+kernel)
theorem s33_s_6:SliceProp true s33_R s33_T (0xff00ff00ff00ff,6,[0,2,1,4],false):=mkSlice (w:=0) s33_B s11_B s11_L (by decide+kernel)
theorem s33_s_7:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s33_B s29_B s29_L (by decide+kernel)
theorem s33_s_8:SliceProp true s33_R s33_T (0xff000000ff0000,4,[1,2,0],true):=mkSlice (w:=16) s33_B s4_B s4_L (by decide+kernel)
theorem s33_s_9:SliceProp true s33_R s33_T (0xffff0000ffff0000,5,[2,3,1,0],true):=mkSlice (w:=16) s33_B s31_B s31_L (by decide+kernel)
theorem s33_s_10:SliceProp true s33_R s33_T (0xaaaa0000aaaa,3,[1,2,3],false):=mkSlice (w:=1) s33_B s9_B s9_L (by decide+kernel)
theorem s33_s_11:SliceProp true s33_R s33_T (0x5555555555555555,5,[2,1,4,3],false):=mkSlice (w:=0) s33_B s30_B s30_L (by decide+kernel)
theorem s33_s_12:SliceProp true s33_R s33_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s33_B s32_B s32_L (by decide+kernel)
def s33_Z:List SliceD:=[(0x22002200220022,3,[2,4],false),(0x3333333333333333,4,[2,4,3],false),(0xf0f00000f0f0000,4,[1,3,0],true),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xa0a00000a0a0000,3,[1,3],true),(0x55005500550055,4,[2,1,4],false),(0xff00ff00ff00ff,6,[0,2,1,4],false),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xff000000ff0000,4,[1,2,0],true),(0xffff0000ffff0000,5,[2,3,1,0],true),(0xaaaa0000aaaa,3,[1,2,3],false),(0x5555555555555555,5,[2,1,4,3],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s33_s_0
 · exact s33_s_1
 · exact s33_s_2
 · exact s33_s_3
 · exact s33_s_4
 · exact s33_s_5
 · exact s33_s_6
 · exact s33_s_7
 · exact s33_s_8
 · exact s33_s_9
 · exact s33_s_10
 · exact s33_s_11
 · exact s33_s_12
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[4,5,6,7,11,15,16,17,23,27,31],[0,1,2,3,8,9,10,12,13,14,18,19,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[16,32,64,0x80,0x800,0x8000,0x10000,0x20000,0x800000,0x8000000,0x80000000]
def s33_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 13 13 0x1fffff 11 21 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65544,5) else (14,5)) else (bif bt v 4 then (5,5) else (2,5))) else (bif bt v 3 then (65539,4) else (65537,4))) else (bif bt v 2 then (bif bt v 3 then (7,4) else (1,4)) else (65541,3))) else (0,1))
def s33s:=Packed.states g_in5 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_5:=s33s 2 [0x1e1c92e623c5c]
set_option maxHeartbeats 0 in
theorem s33_l_5:LevelN true s33_T 5 s33_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s33h 6 16 [0x2db6d]) s33_cfg (LevelN_nil true s33_T 4) rfl rfl (by decide+kernel)
def s33_x_5:=toC256 s33_d_5
set_option maxHeartbeats 0 in
theorem s33_n_5:2=s33_d_5.length:=rfl
def s33_d_6:=s33s 3 [0x3923fc43f3c3e]
set_option maxHeartbeats 0 in
theorem s33_l_6:LevelN true s33_T 6 s33_d_6:=levelStep_fast (nl:=2) (nx:=s33_x_5) (s33h 25 16 [0x16c055729e85714f2225bf]) s33_cfg s33_l_5 s33_n_5 rfl (by decide+kernel)
def s33_x_6:=toC256 s33_d_6
set_option maxHeartbeats 0 in
theorem s33_n_6:3=s33_d_6.length:=rfl
def s33_d_7:=s33s 1 [31]
set_option maxHeartbeats 0 in
theorem s33_l_7:LevelN true s33_T 7 s33_d_7:=levelStep_fast (nl:=3) (nx:=s33_x_6) (s33h 11 16 [0x9261cc73]) s33_cfg s33_l_6 s33_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 8 := lowSearch s33_B s33_l_7 (by decide +kernel)

def s34_T:Nat:=0x8380cf008380cf00
def s34_R:List Nat:=[0,1,2,3,4]
def s34_E:List (Nat×Nat×Nat):=[(0,22,23),(1,12,14),(2,8,12),(3,0,8),(4,7,23)]
set_option maxHeartbeats 0 in
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s34_B s14_B s14_L (by decide+kernel)
def s34_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[8,9,10,11,14,15,23,24,25,31],[0,1,2,3,4,5,6,7,12,13,16,17,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[0x100,0x200,0x400,0x800,0x4000,0x8000,0x800000,0x1000000,0x2000000,0x80000000]
def s34_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x1000,0x2000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in5 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_6:=s34s 1 [31]
set_option maxHeartbeats 0 in
theorem s34_l_6:LevelN true s34_T 6 s34_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 5) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 7 := lowSearch s34_B s34_l_6 (by decide +kernel)

def s35_T:Nat:=0x1898189818981898
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,7,15)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xff00ff00ff00ff00,5,[0,1,2],false):=mkSlice (w:=8) s35_B s0_B s0_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xff00ff00ff00ff00,5,[0,1,2],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[3,4,7,11,12],[0,1,2,5,6,8,9,10,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[8,16,0x80,0x800,0x1000]
def s35_QM:List Nat:=[1,2,4,32,64,0x100,0x200,0x400,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_5:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_5:LevelN true s35_T 5 s35_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 6 := lowSearch s35_B s35_l_5 (by decide +kernel)

def s36_T:Nat:=0x2acc2acc2acc2acc
def s36_R:List Nat:=[0,1,2,3]
def s36_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s36_B s5_B s5_L (by decide+kernel)
def s36_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s36_s_0
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x2000]
def s36_QM:List Nat:=[1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s36s:=Packed.states g_in4 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 1 [15]
set_option maxHeartbeats 0 in
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 4 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 5 := lowSearch s36_B s36_l_4 (by decide +kernel)

def s37_T:Nat:=0xabccabccabccabcc
def s37_R:List Nat:=[0,1,2,3]
def s37_E:List (Nat×Nat×Nat):=[(0,10,11),(1,0,2),(2,8,12),(3,0,8)]
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s37_B s12_B s12_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s37_s_0
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[2,3,6,7,8,9,11,13,15],[0,1,4,5,10,12,14])
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[4,8,64,0x80,0x100,0x200,0x800,0x2000,0x8000]
def s37_QM:List Nat:=[1,2,16,32,0x400,0x1000,0x4000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s37s:=Packed.states g_in4 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_4:=s37s 1 [15]
set_option maxHeartbeats 0 in
theorem s37_l_4:LevelN true s37_T 4 s37_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s37h 0 4 [0]) s37_cfg (LevelN_nil true s37_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 5 := lowSearch s37_B s37_l_4 (by decide +kernel)

def s38_T:Nat:=0xaaacaaacaaacaaac
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s38_B s9_B s9_L (by decide+kernel)
def s38_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s38_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_3:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 4 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T:Nat:=0x88a088a088a088a0
def s39_R:List Nat:=[0,1,2,3]
def s39_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
def s39_Z:List SliceD:=[]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=fun _ h=>by cases h
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide)) (by decide+kernel)
def s39_PM:List Nat:=[32,0x80,0x800,0x8000]
def s39_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s39s:=Packed.states g_in4 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_3:=s39s 1 [15]
set_option maxHeartbeats 0 in
theorem s39_l_3:LevelN true s39_T 3 s39_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s39h 0 3 [0]) s39_cfg (LevelN_nil true s39_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 4 := lowSearch s39_B s39_l_3 (by decide +kernel)

def stop_T:Nat:=0xfac83208372a372a
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,0,8),(4,38,54),(5,1,33)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x4400440044004400,4,[2,5,4],true):=mkSlice (w:=10) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x4400000044000000,3,[2,5],true):=mkSlice (w:=26) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc0c0000,3,[0,3],false):=mkSlice (w:=18) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xc0000000c000000,3,[0,5],true):=mkSlice (w:=26) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xcc00cc00000000,3,[4,0,2],false):=mkSlice (w:=34) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xffff00000000,6,[0,3,2,1],false):=mkSlice (w:=32) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xa0000000a00000,3,[1,5],true):=mkSlice (w:=21) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c,3,[0,3],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xa0a00000000,3,[1,3],false):=mkSlice (w:=33) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x5555000055550000,6,[2,5,3,1],false):=mkSlice (w:=16) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xff000000ff0000,6,[1,5,0,2],false):=mkSlice (w:=16) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[1,5,4],true):=mkSlice (w:=5) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,5,[4,3,2,1],false):=mkSlice (w:=33) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0x303000003030000,4,[0,3,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xaaaa00000000,4,[3,2,1],false):=mkSlice (w:=33) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xa0a0a0a00000000,4,[4,1,3],false):=mkSlice (w:=33) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0x5500550055005500,5,[1,5,4,2],true):=mkSlice (w:=8) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x4444000044440000,4,[2,5,3],false):=mkSlice (w:=18) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0xcccc0000,4,[0,3,2],false):=mkSlice (w:=18) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,6,[1,3,5,4],true):=mkSlice (w:=1) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x3333000033330000,5,[3,0,2,5],false):=mkSlice (w:=16) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xffff0000,5,[0,3,2,1],false):=mkSlice (w:=16) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x5500000055000000,4,[1,5,2],true):=mkSlice (w:=24) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],true):=mkSlice (w:=10) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xcccccccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,5,4,1],true):=mkSlice (w:=1) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xcc000000cc000000,4,[0,2,5],true):=mkSlice (w:=26) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xa0a00000a0a0000,5,[1,3,5],true):=mkSlice (w:=17) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[0,2,5,4],true):=mkSlice (w:=10) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0x30300000303,4,[0,3,5],false):=mkSlice (w:=0) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[4,5,0,2,3],false):=mkSlice (w:=2) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,5,1],true):=mkSlice (w:=17) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0x550000005500,3,[1,5,2],true):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[1,5,4,0],true):=mkSlice (w:=8) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0xf0f0000,4,[0,3,1],false):=mkSlice (w:=16) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0x333300003333,5,[3,0,2,5],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0xf0000000f00000,4,[1,5,0],false):=mkSlice (w:=20) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xff000000ff000000,5,[1,0,2,5],true):=mkSlice (w:=24) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xa0a0a0a000000000,3,[4,3,1],false):=mkSlice (w:=37) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xaaaa0000aaaa0000,6,[2,1,3,5],true):=mkSlice (w:=17) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xf000f000f000f0,5,[4,1,5,0],false):=mkSlice (w:=4) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x5555555500000000,4,[2,4,3,1],false):=mkSlice (w:=32) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xf0f0f0f,4,[0,3,1],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xaa000000aa,3,[2,5,1],true):=mkSlice (w:=1) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x5050505000000000,3,[4,3,1],false):=mkSlice (w:=36) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xaaaa0000aaaa,5,[1,2,5,3],true):=mkSlice (w:=1) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xa0a00000a0a,4,[1,3,5],true):=mkSlice (w:=1) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xf0f00000f0f00000,5,[5,3,0,1],false):=mkSlice (w:=20) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xcccc,4,[0,3,2],false):=mkSlice (w:=2) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0xffff,5,[0,3,2,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xc0c00000c0c,4,[0,5,3],false):=mkSlice (w:=2) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[5,0,2,3],false):=mkSlice (w:=18) stop_B s18_B s18_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xf0000000f00,3,[1,5,0],true):=mkSlice (w:=8) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xffff0000ffff,9,[0,5,3,2,1],false):=mkSlice (w:=0) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xff000000ff00,4,[1,5,0,2],true):=mkSlice (w:=8) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,6,[4,0,5,3],false):=mkSlice (w:=2) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[5,0,2],false):=mkSlice (w:=18) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0xa0a00000a0a00000,4,[1,3,5],true):=mkSlice (w:=21) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xf0f,4,[0,3,1],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,10,[4,0,5,3,1],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xffff0000ffff0000,10,[5,0,2,3,1],false):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0xff000000ff,4,[0,1,5,2],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xcccc0000cccc,5,[0,5,3,2],false):=mkSlice (w:=2) stop_B s30_B s30_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xf0f00000f0f,7,[0,5,3,1],false):=mkSlice (w:=0) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0x5555555555555555,7,[4,2,5,3,1],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0xff00ff00ff00ff,7,[4,1,5,0,2],false):=mkSlice (w:=0) stop_B s34_B s34_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x4400440044004400,4,[2,5,4],true),(0x4400000044000000,3,[2,5],true),(0xc0c0000,3,[0,3],false),(0xc0000000c000000,3,[0,5],true),(0xcc00cc00000000,3,[4,0,2],false),(0xffff00000000,6,[0,3,2,1],false),(0xa0000000a00000,3,[1,5],true),(0xc0c0c0c,3,[0,3],false),(0xa0a00000000,3,[1,3],false),(0x5555000055550000,6,[2,5,3,1],false),(0xff000000ff0000,6,[1,5,0,2],false),(0xa000a000a000a0,4,[1,5,4],true),(0xaaaaaaaa00000000,5,[4,3,2,1],false),(0x303000003030000,4,[0,3,5],false),(0xaaaa00000000,4,[3,2,1],false),(0xa0a0a0a00000000,4,[4,1,3],false),(0x5500550055005500,5,[1,5,4,2],true),(0x4444000044440000,4,[2,5,3],false),(0xcccc0000,4,[0,3,2],false),(0xa0a0a0a0a0a0a0a,6,[1,3,5,4],true),(0x3333000033330000,5,[3,0,2,5],false),(0xffff0000,5,[0,3,2,1],false),(0x5500000055000000,4,[1,5,2],true),(0xc000c000c000c00,4,[0,5,4],true),(0xcccccccc,4,[0,3,2],false),(0xaa00aa00aa00aa,5,[2,5,4,1],true),(0xcc000000cc000000,4,[0,2,5],true),(0xa0a00000a0a0000,5,[1,3,5],true),(0xcc00cc00cc00cc00,5,[0,2,5,4],true),(0x30300000303,4,[0,3,5],false),(0xcccccccccccccccc,8,[4,5,0,2,3],false),(0xaa000000aa0000,4,[2,5,1],true),(0x550000005500,3,[1,5,2],true),(0xf000f000f000f00,5,[1,5,4,0],true),(0xf0f0000,4,[0,3,1],false),(0x333300003333,5,[3,0,2,5],false),(0xf0000000f00000,4,[1,5,0],false),(0xff000000ff000000,5,[1,0,2,5],true),(0xa0a0a0a000000000,3,[4,3,1],false),(0xaaaa0000aaaa0000,6,[2,1,3,5],true),(0xf000f000f000f0,5,[4,1,5,0],false),(0x5555555500000000,4,[2,4,3,1],false),(0xf0f0f0f,4,[0,3,1],false),(0xaa000000aa,3,[2,5,1],true),(0x5050505000000000,3,[4,3,1],false),(0xaaaa0000aaaa,5,[1,2,5,3],true),(0xa0a00000a0a,4,[1,3,5],true),(0xf0f00000f0f00000,5,[5,3,0,1],false),(0xcccc,4,[0,3,2],false),(0xffff,5,[0,3,2,1],false),(0xc0c00000c0c,4,[0,5,3],false),(0xcccc0000cccc0000,6,[5,0,2,3],false),(0xf0000000f00,3,[1,5,0],true),(0xffff0000ffff,9,[0,5,3,2,1],false),(0xff000000ff00,4,[1,5,0,2],true),(0xc0c0c0c0c0c0c0c,6,[4,0,5,3],false),(0xcc000000cc0000,3,[5,0,2],false),(0xa0a00000a0a00000,4,[1,3,5],true),(0xf0f,4,[0,3,1],false),(0xf0f0f0f0f0f0f0f,10,[4,0,5,3,1],false),(0xffff0000ffff0000,10,[5,0,2,3,1],false),(0xff000000ff,4,[0,1,5,2],false),(0xcccc0000cccc,5,[0,5,3,2],false),(0xf0f00000f0f,7,[0,5,3,1],false),(0x5555555555555555,7,[4,2,5,3,1],false),(0xff00ff00ff00ff,7,[4,1,5,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact stop_s_0
 · exact stop_s_1
 · exact stop_s_2
 · exact stop_s_3
 · exact stop_s_4
 · exact stop_s_5
 · exact stop_s_6
 · exact stop_s_7
 · exact stop_s_8
 · exact stop_s_9
 · exact stop_s_10
 · exact stop_s_11
 · exact stop_s_12
 · exact stop_s_13
 · exact stop_s_14
 · exact stop_s_15
 · exact stop_s_16
 · exact stop_s_17
 · exact stop_s_18
 · exact stop_s_19
 · exact stop_s_20
 · exact stop_s_21
 · exact stop_s_22
 · exact stop_s_23
 · exact stop_s_24
 · exact stop_s_25
 · exact stop_s_26
 · exact stop_s_27
 · exact stop_s_28
 · exact stop_s_29
 · exact stop_s_30
 · exact stop_s_31
 · exact stop_s_32
 · exact stop_s_33
 · exact stop_s_34
 · exact stop_s_35
 · exact stop_s_36
 · exact stop_s_37
 · exact stop_s_38
 · exact stop_s_39
 · exact stop_s_40
 · exact stop_s_41
 · exact stop_s_42
 · exact stop_s_43
 · exact stop_s_44
 · exact stop_s_45
 · exact stop_s_46
 · exact stop_s_47
 · exact stop_s_48
 · exact stop_s_49
 · exact stop_s_50
 · exact stop_s_51
 · exact stop_s_52
 · exact stop_s_53
 · exact stop_s_54
 · exact stop_s_55
 · exact stop_s_56
 · exact stop_s_57
 · exact stop_s_58
 · exact stop_s_59
 · exact stop_s_60
 · exact stop_s_61
 · exact stop_s_62
 · exact stop_s_63
 · exact stop_s_64
 · exact stop_s_65
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(30,[(0,0,1)]),(38,[]),(39,[]),(40,[]),(41,[]),(42,[]),(43,[]),(44,[]),(30,[(3,1,4)]),(30,[(1,1,2)]),(45,[]),(46,[]),(47,[]),(48,[]),(49,[]),(50,[]),(5,[(3,1,3)]),(10,[(0,0,1)]),(51,[]),(52,[]),(53,[(0,0,2),(1,5,3)]),(54,[]),(55,[]),(56,[]),(57,[]),(58,[]),(10,[(2,0,1)]),(30,[(0,0,1),(3,1,4)]),(30,[(0,0,1),(1,1,2)]),(53,[(2,0,2)]),(53,[]),(59,[(0,1,3),(0,4,2),(1,5,6)]),(53,[(0,1,4)]),(53,[(2,1,2)]),(59,[(1,1,2),(2,4,3),(3,6,5)]),(59,[(1,1,3),(0,4,2),(3,6,5)]),(53,[(0,1,4),(1,5,2)]),(59,[(1,2,3),(0,2,3)]),(60,[(0,0,4),(1,5,3)]),(61,[]),(53,[(1,0,2)]),(62,[]),(59,[(0,1,3),(3,5,2)]),(59,[(3,3,4),(3,5,2)]),(53,[(0,1,4),(3,5,2)]),(59,[(0,1,4),(0,3,2),(1,5,6)]),(53,[(3,2,4)]),(53,[(0,1,2)]),(59,[(0,1,3),(1,5,2)]),(60,[(0,0,4),(3,5,1)]),(53,[(0,0,2)]),(59,[(0,2,4),(1,5,3)]),(59,[(0,2,4),(3,5,1)]),(60,[(0,0,4),(3,5,3)]),(59,[(0,2,4),(3,5,3)]),(53,[(0,0,4)]),(59,[(0,1,4),(3,5,2)]),(59,[(0,1,4),(1,5,2)]),(59,[(0,1,3),(0,5,4)]),(59,[(0,2,4),(0,1,3)]),(59,[(2,1,2),(3,5,4)]),(53,[(0,0,1)]),(59,[(2,1,2),(3,5,3)]),(59,[(2,1,2),(1,5,3)]),(53,[(3,0,2)]),(60,[(0,0,4),(1,5,1)]),(59,[(0,1,4),(1,5,3)]),(59,[(0,1,3),(0,5,2)]),(59,[(3,2,3),(3,5,4)]),(53,[(3,0,1)]),(53,[(0,2,4)]),(53,[(3,0,4)]),(59,[(3,3,4),(1,5,2)]),(59,[(0,1,4),(3,5,3)]),(59,[(3,3,4),(3,5,1)]),(53,[(0,0,2),(3,5,1)]),(60,[(3,1,0),(2,4,3),(1,6,5)]),(60,[(0,1,4),(2,3,0),(1,6,5)]),(60,[(3,3,4),(3,5,0)]),(60,[(3,3,4),(1,0,1)]),(60,[(0,1,3),(0,0,4)]),(53,[(0,0,2),(1,5,3),(0,4,6)]),(59,[(0,1,3),(3,5,4)]),(39,[(0,1,3)]),(60,[(0,0,4),(2,1,3)]),(60,[(1,0,3)]),(53,[(0,1,4),(3,5,0)]),(59,[(2,2,3),(3,5,1)]),(60,[(0,1,3),(3,0,4)]),(59,[(0,1,3),(2,5,2)]),(59,[(2,2,3),(0,5,4)]),(63,[(0,0,2)]),(59,[(0,3,2),(1,3,2),(3,5,6)]),(53,[(0,0,2),(1,5,3),(1,0,2)]),(53,[(0,0,2),(1,5,3),(0,4,1)]),(53,[(0,0,2),(1,5,3),(0,6,1)]),(60,[(2,0,3)]),(60,[(1,0,3),(0,5,4)]),(60,[(3,0,4)]),(59,[(1,3,4),(0,1,3)]),(59,[(0,1,3)]),(59,[(0,1,3),(1,2,3)]),(59,[(0,1,3),(1,5,2),(0,0,2)]),(60,[(1,0,1),(0,5,4)]),(53,[(0,0,2),(3,5,0),(1,5,3)]),(53,[(3,0,1),(3,5,2)]),(60,[(3,3,4),(1,5,0)]),(59,[(0,0,2),(0,1,3)]),(59,[(0,1,3),(3,5,2),(0,0,2)]),(60,[(0,1,3),(1,5,2),(0,4,6)]),(59,[(1,1,2),(3,3,4)]),(59,[(1,3,4),(1,1,2)]),(60,[]),(53,[(2,4,2),(3,5,0),(1,6,3)]),(53,[(3,2,4),(3,5,1)]),(59,[(0,1,3),(3,2,4)]),(59,[(0,1,4),(0,2,3)]),(60,[(0,1,3),(1,5,2),(2,6,0)]),(60,[(3,1,3),(0,0,4)]),(59,[(0,0,2),(2,1,4)]),(60,[(2,1,3),(3,0,4)]),(59,[(2,1,2),(0,2,3)]),(60,[(0,1,3),(1,5,2),(2,4,0)]),(59,[(0,2,4),(1,5,1)]),(59,[(2,2,3),(3,2,3)]),(60,[(0,0,4)]),(59,[(0,1,3),(0,0,2),(2,4,6)]),(59,[(0,1,4),(3,2,3)]),(59,[(0,1,3),(0,4,5),(0,6,2)]),(59,[(2,1,3)]),(59,[(0,2,4),(3,1,3)]),(59,[(2,1,4)]),(59,[(3,2,4),(2,1,3)]),(53,[(0,0,4),(3,5,1)]),(60,[(3,0,3),(3,5,4)]),(60,[(3,0,4),(0,0,4)]),(59,[(0,2,4),(2,1,2)]),(53,[(0,0,4),(1,5,2)]),(59,[(1,1,2)]),(59,[(2,1,2),(1,5,4)]),(53,[(1,2,4)]),(59,[(2,1,2)]),(59,[(0,1,4)]),(59,[(2,1,4),(3,2,3)]),(53,[(0,1,4),(2,0,2)]),(59,[(2,2,3),(1,1,2)]),(59,[(0,0,2),(2,1,3)]),(59,[(0,1,2)]),(59,[(3,1,2),(1,5,3)]),(60,[(0,1,3),(1,5,2),(0,6,0)]),(60,[(0,1,3),(0,4,0),(1,5,6)]),(60,[(3,0,1),(3,5,4)]),(59,[(0,0,4),(0,1,3)]),(59,[(1,1,2),(3,3,2),(3,6,5)]),(60,[(2,0,4)]),(59,[(3,3,4),(3,1,2)]),(53,[(2,2,4)]),(59,[(0,2,3)]),(59,[(0,0,2),(2,1,2)]),(59,[(0,2,4),(1,1,3)]),(59,[(0,3,4)]),(60,[(1,1,3),(0,0,4)]),(59,[(1,1,2),(0,5,4)]),(59,[(3,3,4)]),(53,[(0,0,2),(1,5,3),(1,5,1)]),(59,[(3,2,3)]),(59,[(1,2,3),(0,1,4)]),(59,[(2,2,4),(1,1,2)]),(59,[(3,1,2),(3,5,4)]),(59,[(1,3,4)]),(59,[(0,0,2),(0,1,4)]),(59,[(0,2,4)]),(59,[(3,2,4)]),(59,[(3,2,3),(3,5,1)]),(59,[(0,2,4),(1,1,2)]),(59,[(1,1,3),(0,5,4)]),(59,[(1,1,3),(2,5,2)]),(59,[(1,1,3)]),(59,[(3,2,4),(1,5,3)]),(59,[(1,1,4),(2,5,2)]),(59,[(2,1,2),(1,5,3),(0,0,2)]),(59,[(0,2,3),(3,5,4)]),(59,[(1,2,4)]),(59,[(0,0,2),(1,1,2)]),(59,[(1,2,3),(0,5,4)]),(59,[(2,2,3)]),(59,[(0,2,3),(3,5,1)]),(59,[(0,1,3),(1,5,2),(0,4,2)]),(59,[(2,1,3),(1,5,2)]),(59,[(2,1,2),(3,5,0)]),(59,[(0,2,4),(3,2,3)]),(59,[(3,2,3),(1,5,4)]),(59,[(1,2,3)]),(59,[(2,2,3),(3,5,4)]),(59,[(3,4,2),(3,5,1),(0,0,2)]),(53,[(3,0,4),(1,5,2)]),(60,[(0,1,3),(1,5,2),(0,4,0)]),(60,[(1,3,4),(0,5,0)]),(59,[(3,3,4),(3,2,3)]),(59,[(3,1,2),(3,5,3)]),(53,[(1,0,2),(0,5,1)]),(59,[(3,1,3),(3,5,4)]),(59,[(1,1,3),(0,0,2)]),(53,[(0,0,2),(1,5,3),(0,4,6),(3,7,1)]),(60,[(0,1,4),(3,0,3)]),(59,[(1,2,3),(0,2,4)]),(59,[(3,3,2),(3,5,1),(0,0,2)]),(59,[(3,3,4),(0,2,3)]),(60,[(2,1,4),(3,5,0)]),(59,[(2,2,4),(3,5,1)]),(59,[(3,1,4),(3,5,3)]),(59,[(2,2,4),(3,2,3)]),(59,[(1,1,3),(0,5,2)]),(59,[(3,1,2)]),(59,[(0,0,4),(0,1,4)]),(59,[(2,3,4),(3,5,1)]),(59,[(3,4,3),(3,5,1),(0,0,2)]),(59,[(2,1,4),(2,3,2),(1,6,5)]),(59,[(2,1,4),(1,5,2)]),(59,[(0,0,2),(1,2,3)]),(60,[(2,3,4),(3,5,0)]),(59,[(1,1,2),(3,4,2),(3,6,5)]),(59,[(1,1,4)]),(59,[(3,1,4)]),(59,[(0,0,4),(2,1,2)]),(59,[(2,1,3),(0,0,2),(2,4,6)]),(59,[(2,3,4),(3,5,2)]),(59,[(1,1,4),(2,5,3)]),(59,[(0,1,2),(3,5,4)]),(59,[(2,1,4),(1,5,3)]),(59,[(2,1,4),(1,5,3),(0,0,2)]),(59,[(3,1,3)]),(59,[(1,1,4),(2,5,3),(0,0,2)]),(59,[(2,2,4),(2,1,2)]),(59,[(1,1,4),(0,0,2)]),(59,[(0,0,2),(2,2,3)]),(59,[(3,2,4),(3,5,1)]),(59,[(3,1,4),(1,5,3)]),(59,[(3,1,2),(1,5,3),(0,0,2)]),(53,[(0,0,2),(1,5,3),(3,5,1)]),(60,[(3,0,1),(1,5,3)]),(60,[(3,0,4),(1,5,3)]),(59,[(0,4,2),(1,5,3),(0,0,2)]),(59,[(0,0,4),(1,1,2)]),(60,[(1,1,0),(1,4,3),(0,6,5)]),(60,[(0,1,4),(0,0,3)]),(59,[(0,2,4),(2,1,3)]),(59,[(2,1,2),(2,5,3)]),(59,[(1,1,2),(0,3,5),(0,0,2)]),(59,[(3,4,2),(1,5,3),(0,0,2)]),(59,[(1,3,4),(3,2,3)]),(59,[(1,1,3),(0,0,2),(2,4,6)]),(59,[(0,0,2),(1,2,4)]),(59,[(3,1,3),(3,5,2)]),(59,[(3,1,4),(3,5,2)]),(59,[(2,1,3),(3,5,2)]),(59,[(2,2,4),(0,1,3)]),(59,[(2,1,2),(3,5,3),(0,0,2)]),(59,[(0,0,2),(3,2,3)]),(59,[(1,1,2),(3,3,5),(0,0,2)]),(60,[(3,3,4)]),(59,[(1,3,4),(0,5,2)]),(59,[(0,2,3),(0,0,2)]),(59,[(2,1,4),(3,5,2)]),(59,[(1,2,4),(2,5,3)]),(59,[(3,1,4),(1,5,2)]),(60,[(1,1,3),(0,5,4)]),(59,[(0,3,4),(0,0,2)]),(59,[(0,0,2),(3,3,4)]),(60,[(1,1,4),(0,5,0)]),(59,[(2,2,4),(1,5,3)]),(59,[(0,0,2),(2,2,4)]),(59,[(2,3,4)]),(60,[(1,3,4),(1,0,1)]),(59,[(0,1,2),(3,5,3)]),(59,[(2,4,3),(3,5,1),(0,0,2)]),(60,[(1,1,3),(0,4,0),(3,6,5)]),(59,[(2,1,2),(0,0,2),(2,4,6)]),(60,[(0,0,3),(3,5,4)]),(59,[(0,1,4),(1,5,3),(0,0,2)]),(59,[(1,2,3),(0,5,1)]),(59,[(0,1,3),(1,5,2),(0,0,2),(2,4,7)]),(59,[(2,1,2),(2,3,4)]),(59,[(3,2,3),(3,5,0)]),(59,[(0,0,2),(3,1,3)]),(60,[(1,0,4)]),(59,[(0,0,2),(2,3,4)]),(60,[(1,0,1)]),(59,[(2,2,4),(3,1,3)]),(59,[(3,1,3),(1,5,2)]),(59,[(0,3,2),(2,1,5),(0,0,2)]),(59,[(0,2,4),(0,0,2)]),(59,[(1,1,2),(0,5,3)]),(59,[(1,4,2),(3,3,5),(0,0,2)]),(53,[(2,0,4)]),(60,[(2,1,4),(3,0,3)]),(59,[(0,1,3),(1,4,3),(0,0,2)]),(59,[(2,3,4),(1,5,2)]),(53,[(0,0,4),(3,5,2)]),(60,[(1,0,1),(2,5,3)]),(59,[(3,1,2),(3,5,3),(0,0,2)]),(59,[(0,4,2),(2,1,5),(0,0,2)]),(60,[(3,3,4),(2,0,1)]),(59,[(3,1,3),(0,0,2),(2,4,6)]),(60,[(3,0,3)]),(60,[(3,0,1)]),(59,[(3,2,4),(3,5,3)]),(59,[(1,2,4),(0,1,3)]),(59,[(2,2,4)]),(59,[(1,1,2),(0,4,2),(3,6,5)]),(59,[(2,1,2),(1,5,3),(3,5,0)]),(59,[(1,1,4),(0,5,2)]),(60,[(0,1,4),(3,5,0)]),(59,[(1,1,2),(3,3,2),(3,6,5),(0,0,2)]),(60,[(0,1,3),(1,5,2),(0,4,6),(3,7,0)]),(59,[(0,1,3),(1,5,4)]),(59,[(0,0,2),(1,3,4)]),(59,[(2,1,2),(3,5,3),(3,5,0)]),(59,[(0,0,2),(0,1,2)]),(60,[(1,1,3),(0,5,0)]),(59,[(1,1,2),(2,5,3)]),(9,[(0,0,1)]),(59,[(2,1,2),(0,5,4)]),(59,[(0,4,2),(1,3,2),(3,5,6)]),(59,[(1,3,4),(0,5,1)]),(59,[(0,1,2),(1,5,3)]),(59,[]),(59,[(0,3,4),(0,0,4)]),(59,[(1,2,3),(3,5,4)]),(59,[(1,3,4),(2,5,2)]),(59,[(2,1,2),(0,3,4)]),(59,[(0,0,4),(3,2,3)]),(59,[(2,2,4),(3,5,3)]),(59,[(3,4,2),(3,5,3),(0,0,2)]),(60,[(1,1,0),(2,4,3),(3,6,5)]),(59,[(0,0,2),(3,1,4)]),(59,[(1,1,4),(0,5,3)]),(59,[(2,1,4),(3,5,3)]),(53,[(2,0,2),(0,0,2)]),(59,[(0,4,2),(3,5,3),(0,0,2)]),(53,[(3,2,4),(3,5,0)]),(59,[(3,2,3),(0,5,4)]),(59,[(1,2,4),(0,5,3)]),(59,[(1,4,2),(0,3,5),(0,0,2)]),(59,[(0,4,2),(1,5,3),(0,5,0)]),(59,[(3,1,4),(1,5,3),(0,0,2)]),(59,[(1,4,3),(0,1,5),(0,0,2)]),(60,[(3,1,4)]),(59,[(3,2,4),(3,5,0)]),(59,[(0,0,2),(3,2,4)]),(53,[(3,0,4),(3,5,2)]),(59,[(1,1,2),(0,1,2)]),(53,[(0,0,2),(1,5,1)]),(59,[(0,0,4),(3,1,3)]),(60,[(0,3,4)]),(60,[(2,1,3)]),(60,[(0,0,1)]),(60,[(0,0,3)]),(60,[(0,1,4)]),(60,[(1,1,3)]),(60,[(2,0,1),(3,5,4)]),(59,[(1,3,4),(2,1,2)]),(59,[(0,0,4),(3,5,2)]),(60,[(2,0,1)]),(59,[(0,0,2)]),(59,[(1,1,2),(0,0,2),(2,4,6)]),(59,[(1,2,3),(0,5,0)]),(59,[(0,0,2),(3,1,2)]),(60,[(1,3,4)]),(59,[(1,2,4),(0,5,1)]),(59,[(0,3,4),(1,5,2)]),(60,[(2,1,3),(0,4,0),(3,6,3)]),(59,[(0,1,4),(3,5,3),(0,0,2)]),(59,[(0,1,2),(2,5,3)]),(59,[(0,0,2),(3,5,4)]),(59,[(2,1,4),(3,5,3),(0,0,2)]),(59,[(0,2,3),(0,5,4)]),(59,[(3,1,4),(3,5,3),(0,0,2)]),(59,[(1,1,4),(0,5,3),(0,0,2)]),(59,[(1,1,2),(3,4,2),(0,0,2)]),(59,[(1,1,2),(0,4,0),(0,3,5)]),(60,[(1,0,3),(3,5,4)]),(59,[(0,2,4),(0,5,0)]),(59,[(0,4,2),(3,5,3),(0,5,0)]),(59,[(0,0,4),(3,3,4)]),(59,[(0,1,2),(0,5,4)]),(59,[(0,1,4),(2,2,3)]),(59,[(0,0,4),(0,2,4)]),(59,[(0,0,4),(0,2,3)]),(59,[(2,1,2),(0,1,2)]),(53,[(0,2,4),(3,5,0)]),(59,[(0,4,2),(1,5,3),(0,5,0),(3,7,4)]),(53,[(0,1,2),(3,5,0)]),(59,[(2,2,3),(0,1,3)]),(59,[(2,1,2),(3,4,3),(1,5,6)]),(59,[(2,1,4),(0,0,2),(1,5,6)]),(59,[(3,2,4),(0,2,4)]),(53,[(1,0,2),(0,5,4)]),(59,[(1,1,2),(3,3,2),(0,0,2)]),(59,[(3,3,4),(0,1,3)]),(59,[(0,0,4),(2,2,3)]),(59,[(1,3,2),(0,0,2),(2,4,6)]),(59,[(0,4,2),(2,1,5),(0,5,0)]),(53,[(2,1,4)]),(59,[(0,4,0),(0,4,2),(3,6,3)]),(59,[(3,3,4),(1,5,1)]),(59,[(0,4,3),(2,1,5),(0,0,2)]),(59,[(3,3,4),(2,1,2)]),(60,[(2,0,3),(0,5,4)]),(60,[(0,1,3),(1,5,2),(0,4,6),(0,7,0)]),(59,[(0,2,4),(1,2,4)]),(59,[(2,1,2),(1,4,3),(3,5,6)]),(60,[(1,0,1),(0,0,4)]),(60,[(3,0,1),(0,0,4)]),(60,[(2,0,1),(1,5,3)]),(59,[(0,3,4),(3,5,1)]),(59,[(2,1,2),(0,3,2),(0,0,2)]),(53,[(2,1,2),(3,5,0)]),(60,[(0,1,3),(3,5,0)]),(60,[(2,3,4)]),(60,[(0,0,4),(1,0,3)]),(60,[(2,1,4)]),(60,[(2,1,3),(3,5,0)]),(60,[(0,3,4),(3,5,0)]),(60,[(0,1,3),(3,5,4)]),(60,[(0,0,4),(3,0,3)]),(60,[(0,0,1),(3,5,4)]),(60,[(0,0,1),(1,5,3)]),(59,[(0,0,4),(1,1,3)]),(59,[(2,3,2),(0,0,2),(2,4,6)]),(60,[(3,1,4),(3,5,0)]),(59,[(2,1,2),(3,1,2)]),(59,[(2,1,3),(3,5,4)]),(59,[(0,1,3),(1,1,3),(0,0,2)]),(59,[(0,3,2),(1,3,2),(0,0,2)]),(60,[(0,1,3)]),(60,[(3,1,3),(3,5,4)]),(60,[(2,1,3),(3,5,4)]),(59,[(0,3,4),(3,5,2)]),(59,[(0,0,4)]),(60,[(3,1,3),(3,5,0)]),(59,[(3,1,2),(3,5,3),(0,4,0)]),(53,[(1,2,4),(2,5,3)]),(60,[(3,1,3)]),(60,[(2,0,3),(3,5,4)]),(60,[(0,3,0),(1,3,0),(3,5,6)]),(59,[(0,0,4),(2,1,3)]),(59,[(0,0,4),(1,2,3)]),(60,[(1,3,4),(2,5,2)]),(60,[(1,0,4),(2,5,2)]),(60,[(1,1,4)]),(59,[(0,1,3),(3,5,1),(0,0,2)]),(59,[(0,0,4),(3,1,4)]),(53,[(0,0,2),(0,4,1),(1,5,6)]),(59,[(0,0,4),(3,2,4)]),(59,[(0,1,3),(0,4,5),(0,0,2)]),(59,[(3,4,3),(0,0,2),(1,5,6)]),(53,[(0,1,4),(0,0,2)]),(59,[(2,4,3),(3,5,1),(0,4,0)]),(53,[(3,0,1),(1,5,2)]),(59,[(2,1,3),(0,4,2),(1,5,6)]),(59,[(2,1,3),(0,4,2),(3,6,3)]),(59,[(0,0,4),(3,1,2)]),(60,[(2,1,4),(2,3,0),(1,6,5)]),(60,[(3,1,4),(1,5,3)]),(59,[(3,4,2),(1,5,3),(0,0,2),(2,4,7)]),(59,[(2,4,3),(3,5,2),(0,0,2)]),(59,[(0,0,4),(0,1,2)]),(59,[(2,1,3),(3,1,3),(0,0,2)]),(59,[(0,1,3),(0,4,2),(2,5,6)]),(60,[(0,1,4),(1,5,3)]),(53,[(1,0,4)]),(59,[(0,1,4),(1,5,2),(0,0,2)]),(60,[(3,0,4),(1,1,3)]),(59,[(1,1,3),(2,5,2),(0,0,2)]),(53,[(0,0,2),(1,5,3),(2,4,6)]),(59,[(2,2,3),(1,5,1)]),(53,[(0,0,2),(1,5,3),(3,4,6)]),(59,[(1,1,4),(0,0,2),(2,5,6)]),(59,[(2,2,3),(2,1,2)]),(59,[(3,4,2),(2,3,2),(0,0,2)]),(59,[(3,1,3),(0,4,2),(1,5,6)]),(60,[(3,0,4),(3,3,4)]),(60,[(0,1,4),(0,3,0),(1,5,6)]),(53,[(0,0,2),(1,5,4),(1,5,3)]),(53,[(1,2,4),(0,2,4)]),(59,[(0,1,3),(1,5,4),(0,0,2)]),(59,[(1,1,2),(0,4,0),(3,6,5)]),(59,[(0,1,3),(3,5,4),(0,6,2)]),(60,[(2,0,3),(1,0,3)]),(53,[(0,0,2),(1,0,2),(3,5,6)]),(39,[(2,1,3)]),(59,[(0,1,3),(3,5,4),(0,0,2)]),(59,[(2,1,2),(0,4,0),(1,5,6)]),(60,[(3,0,4),(3,1,3)]),(53,[(1,2,4),(0,5,0)]),(59,[(2,4,3),(3,5,1),(3,5,2)]),(53,[(2,0,4),(1,5,3)]),(59,[(1,4,3),(0,0,2),(2,4,6)]),(59,[(0,1,3),(0,4,5),(0,6,0)]),(59,[(2,1,2),(2,4,3),(1,5,6)]),(59,[(1,1,2),(3,4,2),(0,0,2),(2,4,7)]),(60,[(0,1,3),(1,5,2),(0,4,6),(2,7,0)]),(59,[(2,4,3),(1,5,2),(0,0,2)]),(59,[(2,4,3),(0,0,2),(2,4,6)]),(53,[(0,0,2),(1,5,4)]),(60,[(2,1,4),(1,5,2)]),(59,[(0,1,2),(0,3,4)]),(59,[(1,4,3),(0,0,2),(2,5,6)]),(53,[(0,0,2),(1,0,2)]),(60,[(2,1,4),(1,5,3)]),(60,[(0,1,3),(1,5,2)]),(59,[(0,1,3),(0,0,2),(2,5,6)]),(64,[(0,1,4)]),(59,[(3,4,2),(0,0,2),(2,4,6)]),(59,[(2,2,3),(3,1,4)]),(60,[(1,1,4),(2,5,3)]),(59,[(0,1,3),(0,4,0),(0,5,2)]),(60,[(2,0,4),(1,5,3)]),(53,[(0,0,2),(1,5,3),(3,4,1)]),(60,[(3,0,1),(0,0,3)]),(59,[(0,4,2),(2,1,5),(3,5,3)]),(59,[(1,1,2),(0,4,2),(1,6,3)]),(59,[(0,1,2),(1,1,2),(3,5,6)]),(60,[(0,1,3),(1,5,2),(0,4,6),(0,6,0)]),(59,[(0,1,3),(2,4,3),(3,6,2)]),(59,[(3,2,4),(2,2,4)]),(59,[(0,4,2),(1,1,5),(1,5,3)]),(59,[(0,4,2),(1,4,2),(3,5,6)]),(59,[(0,1,3),(3,5,2),(0,4,0)]),(53,[(2,0,2),(3,0,2)]),(59,[(0,4,2),(0,5,0),(3,6,4)]),(59,[(2,1,3),(0,5,4)]),(59,[(1,1,3),(0,5,2),(0,0,2)]),(53,[(0,0,2),(1,5,3),(3,6,1)]),(60,[(1,1,3),(2,5,0)]),(60,[(0,4,0),(1,3,0),(3,5,6)]),(59,[(0,1,4),(3,5,2),(0,0,2)]),(59,[(0,1,2),(3,3,4)]),(60,[(0,1,3),(1,5,0)]),(60,[(3,1,4),(1,5,0)]),(59,[(2,1,3),(0,4,2),(0,0,2)]),(60,[(2,0,1),(1,0,3)]),(60,[(2,0,3),(1,0,1)]),(59,[(2,4,3),(1,5,1),(3,5,2)]),(59,[(3,1,4),(3,5,3),(0,4,0)]),(59,[(0,1,3),(3,5,4),(0,0,2),(2,4,7)]),(53,[(2,1,4),(1,5,2)]),(59,[(1,3,4),(0,3,4)]),(60,[(0,1,3),(1,5,2),(0,4,6),(0,4,0)]),(59,[(1,1,2),(2,4,3),(0,0,2)]),(59,[(0,1,4),(3,5,3),(3,5,2)]),(53,[(2,0,4),(1,5,2)]),(59,[(0,1,3),(0,4,5),(0,4,0)]),(60,[(0,1,4),(1,5,0)]),(60,[(1,0,4),(2,5,3)]),(60,[(3,1,3),(1,5,0)]),(59,[(0,1,3),(0,4,2),(1,6,3)]),(60,[(2,1,3),(1,5,0)]),(60,[(0,3,4),(1,5,0)]),(59,[(2,1,2),(2,4,3),(0,0,2)]),(59,[(0,1,4),(0,4,0),(3,6,2)]),(59,[(1,1,2),(3,4,2),(1,6,3)]),(59,[(0,1,3),(1,4,3),(0,6,2)]),(59,[(1,2,4),(0,2,3)]),(59,[(0,1,3),(3,4,2),(0,0,2)]),(59,[(0,4,0),(0,3,2),(2,1,6)]),(59,[(0,4,0),(0,4,2),(2,1,6)]),(59,[(0,1,3),(0,4,2),(0,0,2)]),(60,[(3,0,3),(0,0,1)]),(59,[(0,4,0),(3,3,2),(3,6,1)]),(59,[(0,1,3),(1,5,4),(0,6,2)]),(59,[(2,4,3),(3,5,1),(1,6,2)]),(53,[(2,1,4),(3,5,0)]),(59,[(1,1,3),(0,4,2),(2,5,2)]),(59,[(0,1,3),(3,4,2),(1,6,5)]),(59,[(0,4,2),(3,5,3),(3,6,1)]),(59,[(1,1,2),(2,4,3),(0,4,0)]),(53,[(2,2,4),(3,5,0)]),(59,[(0,1,3),(3,3,2),(0,0,2)]),(53,[(0,4,2),(1,4,2),(3,5,6)]),(53,[(0,0,2),(3,5,4),(1,5,3)]),(59,[(0,1,3),(2,4,3),(0,0,2)]),(59,[(0,1,3),(0,4,2),(0,6,0)]),(59,[(2,1,3),(0,4,2),(0,6,0)]),(59,[(2,1,3),(0,1,3)]),(59,[(1,1,3),(2,5,2),(0,0,2),(2,4,7)]),(59,[(2,1,2),(0,4,3),(0,0,2)]),(59,[(0,1,3),(0,4,5),(3,5,2)]),(59,[(0,1,3),(1,5,2),(0,4,6)]),(59,[(2,1,2),(3,5,3),(2,4,3)]),(60,[(0,4,0),(1,4,0),(3,5,6)]),(60,[(0,1,3),(1,5,2),(0,4,6),(1,7,0)]),(53,[(0,0,2),(3,5,4)]),(59,[(0,1,3),(0,4,0),(0,4,2)]),(63,[]),(53,[(2,1,4),(2,0,2)]),(53,[(1,0,4),(2,5,2)]),(59,[(0,4,2),(1,1,5),(0,6,3)]),(59,[(2,4,3),(2,3,2),(0,0,2)]),(53,[(0,0,2),(1,5,4),(1,5,1)]),(59,[(0,4,2),(1,5,3),(0,1,6)]),(59,[(0,1,3),(0,4,0),(3,6,2)]),(59,[(1,1,2),(2,4,3),(0,0,2),(2,4,7)]),(59,[(2,1,3),(3,1,3)]),(59,[(2,1,2),(2,4,3),(1,5,6),(0,0,2)]),(59,[(2,4,3),(3,5,1),(0,4,6)]),(53,[(2,1,4),(0,0,2)]),(59,[(0,4,2),(2,1,5),(3,6,3)]),(59,[(1,1,2),(3,4,2),(0,3,5)]),(60,[(0,1,3),(1,5,2),(2,4,0),(3,7,6)]),(60,[(0,1,3),(1,5,2),(2,6,0),(3,7,4)]),(10,[(0,0,3)]),(60,[(3,0,3),(2,0,3)]),(59,[(2,1,2),(2,4,3),(0,0,2),(2,4,7)]),(60,[(2,1,3),(0,4,0),(3,6,4)]),(59,[(1,1,2),(0,4,2),(0,3,5)]),(60,[(1,1,0),(3,4,0),(3,6,5)]),(59,[(0,1,3),(1,4,3),(0,0,2),(2,4,7)]),(53,[(1,0,4),(0,5,2)]),(59,[(0,1,3),(1,4,3),(0,0,2),(2,6,7)]),(59,[(0,1,3),(0,4,2),(3,6,3)]),(59,[(0,1,3),(2,4,3),(3,6,2),(0,0,2)]),(59,[(0,1,3),(0,4,5),(0,5,2)]),(59,[(0,1,3),(3,4,2),(0,0,2),(2,4,7)]),(59,[(2,1,3),(0,4,2),(0,6,0),(3,7,4)]),(59,[(0,1,3),(2,4,3),(0,0,2),(2,4,7)]),(59,[(0,1,3),(0,4,5),(0,5,0)]),(59,[(0,1,3),(0,4,2),(0,6,0),(3,7,4)]),(59,[(1,1,2),(2,4,3),(3,6,5),(0,4,0)]),(53,[(2,0,4),(3,5,2)]),(59,[(1,1,2),(2,4,3),(3,6,5),(0,0,2)]),(59,[(2,1,3),(0,4,2),(1,5,6),(0,6,0)]),(53,[(3,2,4),(2,2,4)]),(59,[(0,1,3),(3,5,2),(0,4,2)]),(59,[(0,1,3),(1,4,2),(0,5,6)]),(59,[(0,1,3),(0,4,2),(2,5,6),(0,6,0)]),(53,[(0,0,2),(3,5,4),(1,5,1)]),(60,[(0,1,3),(1,5,0),(0,4,0)]),(60,[(1,1,3),(0,4,0),(2,5,0)]),(60,[(0,1,3),(1,5,2),(0,6,0),(2,4,7)]),(59,[(0,1,3),(3,5,2),(0,0,2),(2,4,7)]),(53,[(0,0,2),(3,5,4),(3,5,1)]),(59,[(0,1,3),(1,5,4),(0,0,2),(2,4,7)]),(59,[(0,1,3),(1,5,4),(0,0,2),(2,6,7)]),(59,[(1,1,3),(0,1,3)]),(60,[(0,1,3),(1,5,2),(0,6,0),(3,7,6)]),(59,[(2,1,3),(0,4,2),(3,6,3),(0,6,0)]),(59,[(0,1,3),(0,4,5),(0,0,2),(2,6,7)]),(59,[(1,1,2),(3,4,2),(1,6,3),(0,0,2)]),(53,[(0,0,2),(1,5,3),(1,4,6)]),(59,[(2,4,3),(2,3,2),(0,0,2),(2,4,7)]),(53,[(0,0,2),(3,4,1),(1,6,5)]),(59,[(0,1,3),(3,4,2),(1,6,5),(0,0,2)]),(60,[(0,4,0),(3,5,4),(1,5,3)]),(59,[(2,1,2),(1,4,3),(0,6,2)]),(59,[(0,1,3),(0,4,2),(1,5,6),(0,6,0)]),(59,[(0,1,3),(0,4,2),(1,5,6),(0,7,0)]),(59,[(2,3,2),(3,3,2),(0,0,2)]),(59,[(2,1,2),(2,4,3),(1,5,6),(0,0,2),(2,4,8)]),(59,[(0,4,0),(3,5,2),(0,4,2)]),(63,[(0,0,2),(3,4,1)]),(59,[(0,4,2),(1,5,3),(0,1,6),(0,5,0)]),(59,[(1,1,2),(0,3,5),(0,0,2),(2,4,7)]),(60,[(0,1,3),(0,4,0),(3,6,4)]),(9,[(0,0,3)]),(60,[(3,0,3),(3,0,4)]),(60,[(1,0,1),(3,0,4)]),(60,[(3,0,1),(2,0,1)]),(59,[(0,1,3),(0,4,5),(3,6,2),(0,0,2)]),(59,[(1,2,4),(0,1,4)]),(60,[(1,0,4),(0,0,4)]),(60,[(1,1,0),(3,3,0),(3,6,5)]),(60,[(0,0,1),(1,0,1)]),(53,[(0,0,4),(2,2,4)]),(59,[(2,4,3),(3,5,1),(3,5,2),(1,6,2)]),(60,[(0,1,0),(1,1,0),(3,5,6)]),(59,[(0,4,2),(1,1,5),(1,5,3),(0,6,3)]),(59,[(1,1,2),(2,4,3),(3,6,5),(0,0,2),(2,4,8)]),(59,[(3,1,4),(3,3,2),(3,6,1)]),(60,[(2,1,0),(0,3,0),(2,4,6)]),(59,[(0,1,3),(0,4,5),(3,6,2)]),(59,[(1,1,2),(3,4,2),(0,3,5),(0,0,2)]),(60,[(0,0,3),(1,0,3)]),(59,[(3,1,3),(3,4,2),(3,6,1)]),(59,[(0,1,3),(0,4,5),(0,4,2)]),(59,[(1,1,2),(0,4,2),(1,6,3),(0,3,5)]),(59,[(1,1,2),(3,4,2),(1,6,3),(0,0,2),(2,4,8)]),(60,[(0,1,0),(2,3,0),(1,6,5)]),(59,[(1,3,4),(0,1,4)]),(60,[(0,1,3),(1,5,2),(0,4,0),(3,7,6)]),(59,[(0,1,3),(0,4,2),(1,6,3),(0,6,0),(3,8,4)]),(60,[(1,1,0),(2,4,3),(3,6,5),(2,4,0)]),(64,[(0,1,4),(3,5,3)]),(60,[(0,1,3),(1,5,2),(0,4,0),(3,7,4)]),(59,[(0,1,3),(0,4,5),(0,4,2),(1,7,3)]),(59,[(0,1,3),(0,4,5),(3,4,2)]),(59,[(2,1,4),(0,2,4)]),(53,[(2,0,4),(0,2,4)]),(65,[(0,1,4),(3,5,3)]),(59,[(2,4,3),(3,5,1),(0,4,6),(0,6,2)]),(59,[(0,1,3),(0,4,2),(3,6,3),(0,6,0)]),(60,[(3,1,3),(0,4,0),(3,6,4)]),(60,[(1,1,3),(0,4,0),(3,6,4)]),(60,[(1,1,0),(2,4,3),(2,4,0)]),(59,[(2,1,4),(3,3,4)]),(59,[(0,1,3),(0,4,2),(1,6,3),(0,6,0)]),(59,[(2,1,4),(3,2,4)]),(60,[(0,1,3),(0,4,0),(1,5,6),(3,6,4)]),(59,[(2,1,4),(0,3,4)]),(59,[(0,1,3),(0,4,2),(1,6,3),(0,0,2)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,5,8,9,10,12,13,17,19,21,24,25,26,28,29,35,41,44,45,51,54,55,57,59,60,61,62,63],[0,2,4,6,7,11,14,15,16,18,20,22,23,27,30,31,32,33,34,36,37,38,39,40,42,43,46,47,48,49,50,52,53,56,58])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,32,0x100,0x200,0x400,0x1000,0x2000,0x20000,0x80000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x800000000,0x20000000000,0x100000000000,0x200000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,4,16,64,0x80,0x800,0x4000,0x8000,0x10000,0x40000,0x100000,0x400000,0x800000,0x8000000,0x40000000,0x80000000,0x100000000,0x200000000,0x400000000,0x1000000000,0x2000000000,0x4000000000,0x8000000000,0x10000000000,0x40000000000,0x80000000000,0x400000000000,0x800000000000,0x1000000000000,0x2000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x400000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 749 749 0x7ffffffff 29 35 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (169,11) else (122,11)) else (bif bt v 10 then (102,11) else (82,11))) else (bif bt v 9 then (bif bt v 10 then (81,11) else (77,11)) else (bif bt v 10 then (52,11) else (36,11)))) else (bif bt v 8 then (bif bt v 9 then (80,10) else (74,10)) else (bif bt v 9 then (71,10) else (70,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (68,10) else (59,10)) else (bif bt v 9 then (58,10) else (57,10))) else (bif bt v 8 then (bif bt v 9 then (31,10) else (29,10)) else (bif bt v 9 then (19,10) else (10,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (61,9) else (55,9)) else (bif bt v 8 then (54,9) else (53,9))) else (bif bt v 7 then (bif bt v 8 then (51,9) else (50,9)) else (bif bt v 8 then (49,9) else (48,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (47,9) else (39,9)) else (bif bt v 8 then (34,9) else (32,9))) else (bif bt v 7 then (bif bt v 8 then (30,9) else (26,9)) else (bif bt v 8 then (25,9) else (21,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (20,9) else (5,9)) else (45,8)) else (bif bt v 7 then (44,8) else (43,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (42,8) else (41,8)) else (bif bt v 7 then (35,8) else (27,8))) else (bif bt v 6 then (bif bt v 7 then (24,8) else (16,8)) else (bif bt v 7 then (9,8) else (6,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (4,8) else (3,8)) else (38,7)) else (bif bt v 6 then (33,7) else (28,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (23,7) else (22,7)) else (bif bt v 6 then (18,7) else (17,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (11,7)) else (65544,6))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (bif bt v 5 then (15,6) else (13,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (12,6) else (8,6)) else (65542,5)) else (bif bt v 4 then (65541,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (65537,5) else (7,5)) else (65543,4)))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65536,4) else (2,4)) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 4 [0x3cac0a0cc9d0185ece1d0c0b64e1d01848ce1]
set_option maxHeartbeats 0 in
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 752 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:4=stop_d_4.length:=rfl
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 749 749 4 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=4) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 56 [0x6584e861cd32c27430bd99613a1848ccb0819bbccb0c2f616274860b11233a435bc956185ec564e90c2b224674861cd38750617b3875063824675040c1ce710a,0xa940617b3a830052f3a94061233a98297974114060e742835be97410316d9d5c8b6cba0c38b6cf80d6f65b6750613f2db3a830e684f996185ec27ccb0c13e246,0xc2d224671dbf866078840c1ce2d2818628316938c30b38919d41030738b3a1418a0c59cea08185a459d22e42d22ce79061c2d22ce980613f1691674894061cd3,0xce30cb0c1ce246659428612332c434b64ab0c21a73274866f36f13c835c393770ac0abb830cc0e9d019809fa4370218abe4c0a0ccb0c398141a1218434a0ccb0,0xadc981b34830919d21839c4cccb0c1]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 17 752 [0x1593feddde0adc53fc56f24c]) (by decide+kernel)
def stopd5_1:=stops 56 [0xa0891957c981cc9d3c848cab0de848ce908c3d0a0a1239816c9d21870919d2134066090e86028278e8e4c0f1d0182ad8243a03050b04843081233a42560cc109,0x1e718617b1074d60c26665dc6862ae90617b3a430e69449d22f650e55dc58612338c30bd9562f624655861cd2ac30e68919d21ae2448cea17b6055861cd60748,0xf474a1586c865a15861c658617b1c74860852d938f40613338f40642938f4066f538f4062d938f406187096ca13957a0316e9e21909465ccb0dc9094cb0c84b7,0x2b05da999975879581b262b73230e5315b97187298a9c187298aa818728e68a09561ae54abe439a55865313993a431cc9899d48561ae4cea0d722558617b]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 24 752 [0x3252aeef0a9575e352ae46a062bab87d2151a8d58b]) (by decide+kernel)
def stopd5_2:=stops 8 [0x6f9b9b2aeb1008c3342edbdcab1e5601ce6c8f2b013f3a42ed81419d23ca0181d2176dee20e9]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 7 755 [0x57570a990]) (by decide+kernel)
def stop_d_5:=(stopd5_0++(stopd5_1++stopd5_2))
theorem stop_l_5:stopL5 stop_d_5:=(LA stopl5_0 (LA stopl5_1 stopl5_2))
def stop_x_5:=toC256 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:120=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 749 749 120 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=120) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 56 [0x9332c318b95617a7861dc44e30af11db9d2dc237e91e104b42dccf083ce16e67846fb2bc20618969ce21e1080ccf081863ce73a168618f39ce21e1030c79d07,0xae4c0e1f418730389c060e7387d0610d387d066027e712a22917d2b48a424c8f199ba323c20788409d21e374255840f127d3a6e7c3c50bccb081e285e65840f1,0x230cd0c2b226675864312ac30ac8c3a430559cd9d61030acb04a790acb03e431cdb03e430acb013f4a431c1333a831c1875060ab1c712a0dc801c4a820660712,0x461da13e16230cd09d0b11866860b11333ac30588c3a42066016294f2601627c866027e16294860ab39d3ac33039d3e50c4c64af159186327684ea1891e13a2b,0x4e8610d36e30588c3b50cc2c]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 123 752 [0x9b7b748956f99c446a4e2225642b6e17edf218c0ef03f2eadf2354ac856dc1df6ed6e5bc6a9cefe2b79ac4e6dc6dfc0383bd7bd30c909308625c9ac474a2bcc,0xdfc40848e8354990af7cc8ae06]) (by decide+kernel)
def stopd6_1:=stops 56 [0x4c027cdb0c39804fa321843427cdb09d0c2666584e861865860ab31b3ac27430558e42c274372008584e840cc10b09de4c0db0c636c0f909d0c39823219bbcbb,0x61cd2c758617b2c75861863275864331875860ab1bb3ac3161233ac30ddb03e42062c1ce858609f13332c304f8c32c30558e09f42c3720013e85840cc027d0be,0x652f2e94060ab8491280c156392a501b9004a82280cc12a51c981f4a030e609c280c1ce7d280c21a7d280cc04fd2a0c5b65d06605b67d040c12665840d70c658,0x80b3a701839c59cfa0c21a2ce7d0613f1673a833013f1674a830b48b39e41980b48b3a641a30c3ad4061333a9406187504501824d0a08a035c32141140684910,0xc059c504fae4c059cfa0c156c059d2a0c39]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 203 761 [0xaf951aa553d6abb5b73c8462febcaab5578add7aa2bfd5a6a1b72f05b91ab27215b7b72df3bfa699c536fef2eadf2354ac856dc30bf6fbfdb8d5677f56c4e6dc,0xe12feeadf255289591adbcb8ac5653dc5ee928152afbcbfb9ac77dbe55b95539b73adbcc9d52a9cdba03b5be43a54a3bcc9945a35acebf72895d7c252de054ea,0x6b5ad4f3a8af2eb5e2575e6dcf6df596f36e52ce10eaace1459929ad640]) (by decide+kernel)
def stopd6_2:=stops 56 [0xe758610d13f3ac3302833ac206602d291f2602d27986602d3e9310c3980b4a621803016948c30738b49e6184345a4f30c27e2d271866027e2d291840cc059d2a,0x860e72ec3086dd29d618435bccf30c21ade27d0610d0e736ca1430869b6c04fc504ebe4c04fceb0cc04ffd2521873013f4a433013f1094d20cc04fd290c27e1c,0x73ac206601ce85f2601ce6d861cc039d190c1cea726da9bb02ec329ab03e4a1420632ca142066085942f2606d942861cc1190818434eb0c15621a75860021a75,0x2129e4c041f3583303e42520cc1290b30cc0f9a5c981f21030739961030739d61839c65cdb0dc839cdb0c1561ce75860e7c86d861c1ce6d86001ce7586ba70e,0x6028275f200c0eb0c380304a42066]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 179 783 [0xc5f814ff0c678318e0c5f8313ecab0be0629c90c5bb7f0adbc15c6a316a4aa18af33bcb78629dbf81efe83db0c4f8a3bfde2dfc77875f78188f278625d6f95af,0x96eb5e1ab719ad121c1dfc0c5f8321e0c839ade7f87bf863fc1dadc31fe1a1c10c7b9597c8310c778319e62faba0c73a73431be0318e45f45f7790e08635cef0,0x947064fc5f0c9b8323fdd8325e0c9390b6eb0e8b5c2a7885874517cb0e890e88191f43a218a766534971870431ee57ee98704322e56913eddb4f4b5a26feb5e1,0x16888c92194f0651c1b064fc1]) (by decide+kernel)
def stopd6_3:=stops 56 [0x6267d720ab6075840cc3d252c3d0a09f3c987a3e43055b0f494840c3982523980a09f3c87303e430558e6094861c142c1290c398042a63a03303c74061cc131,0x29e9b6182ad4f4eb0c50e30ebbab0c55f20050e75a9d861c6da9d86007586ba92ac3301333ac3301875861232ac3301233ac2301413ac2726075f239f6075f26,0x52ac3081333ac308187484ac18cbac1b91b75830559d615e1031961862caba4184cceba41861d2166182aceb08dfe55862891333aeeb43156182ac7144a521b9,0x1a030869e618016e9d618b7c01d21803809d61b95d89d61b9003134a8329b803ac309a8a09d61b909a9d61aebcab0ca7e32e7586e4a7e758642]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 198 810 [0x635ab523c26da8b2cb2184a34ab50b52b486145dba57291aa572fe7df26f18beb58d721fc87d2af0f97c3e551aa4ea94aa55d6a5f6aaca7292cb6fac7929ab29,0x857a217f35e09a6a37f49c99685fb71de65ffa3e29c0a445f0c2fdbe5fffbbff4e465da3d5b8c77c30d4efae443feef57fe65a96ae45aaffe2b55baf54a34bb6,0x6b78f18be977b08230b8d55b5bb2b756abe14aebe115815af8560a235af84c9677c1afb9a6a564cb7bf9b732d496e69b6eb5e7b]) (by decide+kernel)
def stopd6_4:=stops 56 [0x8548c30508429c61340638f4061413cf406e479e80c15671e80c1563923d018284e30c156e0675860a14273af4064273cc30e2dd3e430508869d618434214f3,0x62e13a832a0e43ac35da95611c14ab0863a5598edd995663a15655861c26675861c85275861ca8275861cdea7598e8e2e430e797218716c9d61870c3a430558e,0xabbb0dc8fa0c156a6a7586bb92ad0ac31561bd0999d61bd0c3a4206f428285862ddf47c86f485275840c63e7598f8a0977c8c7cbb0c15663e758631fbb73ac20,0x1033839d210316f9d218b7ef04e9bbf0c5be7886e430ebbbd1ef916f973c84ccab0dc8e64eb0c73ea62758639f10d3ac31cf9899d418434c4cf]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 226 801 [0x916fe069bc1a4f5b81977065bd6ead868fcadc32ce1834ceb70caf80c34beb70cab915f8695c0693cadd5f10348e4db96e9d868fc1a3f662c14829fe1efe83bb,0x7782f72895945eeef0d37832fe1de1a672ba685de8350ea685de1a5f06a1cad24f7f7481987069dc1a570691c150cbf80d279309a069fc197f77c77efe01a770,0xbdc03edbeb19adfdd5bab7781a8f06a1ddf970d53ae010ffba0ccb8be1a9f0941a970665cac331e2f87ee118b443e1f574d0c5a25fb74b05c0206a3d4d0cfc22,0x5f0bfee94ab778263d53a2199f17c4fb89f70f94e8fbf2697fbe1abf0667c19a706adc350d57a9d10ccf8be06add6edb8fb8d62d1778d6fee1ee1aaf5]) (by decide+kernel)
def stopd6_5:=stops 56 [0x33ac30998919d6185ecab0c2f630eb0c32f24ebbc70c30eb0c3048ceb0c30a2ceb0c64230eb0d084cceb1411332ac30a08c3ac2062dd3ac316ede29d61af0cab,0x18668470d23c238591e13e30c64cf09d1030cd08e124784e8c591e13b48619a13a10244cb09d186326784ea198c33c30e6956187344cceb0c26779a7586bcb13,0x51475e79f2a8a142558dd8c2b550c615a83230ad3a318578838c2b82083b8799c1041ce84ce0820e7427704107093338206b88399c20e30a70820e7426384f88,0x2280bb3aa928184b292859a818768c584991f48604999a1024424ccb081661fa7685997187e9da106ac24ccebd31857de88c2bd51c615ba0b0c395]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 165 856 [0x3367355d035ffaaa281a33bed5154c43fee5f7fe79af5aa9669969b6a26f7f3b67b4f35ffaa6279a2455455aa36eeff71dfef946d5690be8da6663156e5f2b91,0x3317ba7294c085fde24628c7b04b5d2106fd69ec482b74a36344091440959f15828cb751c62b288da360902b2dd29db7046fe925b9b02054aa69a8dacffd037]) (by decide+kernel)
def stopd6_6:=stops 56 [0x333c621b84999e1ae310dccf3a51857a815b1876aa4a1b95ea92126478e884991ea0a3440c49440c09333435c40c335440103125515861da110d48f09590d4cf,0x1c18728e7173873e81c70624a51a20e0c496b1c187684715ac67d23830965250b33830eda470648494444e0c3b4e9ce0c3b4238991f7ae30afbd51857b888c09,0x5ca16b18668e888895b7b2222569478c2b655618669918c2b50e4611e31a308f54b18569d48c2b44dce0c3b456ce0c3b473c214e1ea10a7061ce38214e0c4974,0x598c08933553c615a4562061ca2da2061ca105b4384c754d1856dee8c2bca4c611f7b6379488c2b4221d95664a8765]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 107 858 [0x18b0890908a3084ad95cf625095ec4ae9083142497191183f9a20424119a114599ae2e7b1080ab273985cf8959f05630959171864a4918]) (by decide+kernel)
def stopd6_7:=stops 56 [0x18b2b6f94244ab084fa12274a1edf184899687a10244cbbe10912ac22378489d2e3610244cb16b8c30cd08e3247857c610310d081c237a672a88c2b42cef7c8f,0x2ed54ceb0bbbed2eeb05db03e42bc205d9975853c619a62a30a53151856d271d1876df58c2b6fa4615a75630ad0bd18b2be905e8c3b42cef9c8fbc16630cd17d,0xf2803ac205da389d2102ed81d23cac0b90bb601ce7c85db013f3a479581761760181d21761ce5d85d885333ac2ec40c3a47958083e42560bb32eb05d8f29b758,0x4ac17a678e8d6106684ac22a6692d88187692dd610310d0af1d110668578411533480440c3b42bc80440c4342beb0c33425620133c2ed4ccab0bb185585d8]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 173 858 [0xd6432981deae5f0ab17f20b315cdeae35f7574e55d5c6bee9c81bd21bc2baedd6b37e5253dca245748ca7282d250ab310249040945102cc41bd02048a227442a,0x144249494502a1500aa564f79746fcc59573aab718be1bc3df31de6f1057dcbe356fed401fd793797]) (by decide+kernel)
def stopd6_8:=stops 25 [0xd4615b7e630ad16b1851676840bd1bd338239191f7e22de558e2e518769d699396e38ca461da64f7de5bb90881876b8f88187485e88187689c881876deac30cd,0x37c8c2aeff46fbfb1bc65fc95ee4a87e5585e8c2e73b8205e89799c23a308f0827225e675fb8c2b6f]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 62 871 [0x198b2aec1f225101b2895d1b4ad3c4a4512128d8902440ad2090c9f6240988]) (by decide+kernel)
def stop_d_6:=(((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:473=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 749 749 473 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=473) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 56 [0xe16e65a4f9138fe1868865b887a168619de21e1030ccf10f08186779018fe21e4065f88799593e1863ce5b8878618f39ee11c9c8f0888255a20dff95688200ab,0x430ccb4ef081866567799599697e1030e41dedf63f840c38077e038ff80a3f840c38c77e018fe1861c25bca0818677e008fe18625a5b840c30b733c206185b9d,0x43c20f39e43c43c2403c87887840b733c79c2dcbfc0b1fc222295e19a30af0816e19a67840b70cd3bc43c206699e1201169de115548f0c31857840c332d3bf02,0x5b84993edfa3f844430b733c222395e1111c2dccf94102dccf12d0b72fc43c611f81a3f841e73c77a168f39e3bc]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 295 752 [0x6598c9e278912e83ec1ac74105502590f9bd1464f24c64f127364fa293d8d68a3b5f0aa3a0540ea6f0421d103504abf92be2c87d16e820337fa3bc57ab87315c,0x504256a15f02a96aa3a88ea202a3092535b321d204c4a4ae5432f6860de213d20c422348131291bc433a15040e8c2e21b317b2a6fa746f80572c927a7b210c27,0x67627366419916d213ca204c409882341512512c87741866e7575588fb409c4ae905529]) (by decide+kernel)
def stopd7_1:=stops 56 [0x2ab95eaaf82657ca3c30ef0825a78ef08a4257843c12667840d73c67847292bc220f95a83f8225e85b8c23c205bc833ef040b733f03c7f0816e90cf08a02dccf,0x2f4f1fc1089caf1d32272bc4dc89cbf08e56579e11d2dc210195e4068925f842033c77e0c8fe382f4f1fc3889cbfc171fc005e9e3b8011395e40600afc151fc2,0x95e62f83a579c3172bc229195e58c5caf08183a4eb0c75e5d862952ec239795e10754f1dc11cb4af3c3241de3a640a78ee0817a78ee3d8365f0e985e9e3b84dc,0x78a179361e285e5de108789372820789d6103c521d61140789d61e21265d98be0f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 378 760 [0x6b310276645b42f4a249fe9236bcf699d10d5295041b198114660f9436154fcc8c10cac56e235e21588d788931084ae8a309e298813a44cb6213d2cc57913c12,0xe73999fe08dcba7b33b13c3ca4ffcc974f6cfa5b2864f3609ad82364b8c6c0e261856e22d88a3194896a0813a080e96a81367d2c6ca468de996b42b652e24485,0xef101512b1818c9441ff56cb311463de16d67d0ac4c2048dc2d815d7acfa29ef99fe77c25c18a31df572e4b9df57ac562288a23dcc41ba3d854746a01f51bbc0,0x19649fe4107fd5a44b824898]) (by decide+kernel)
def stopd7_2:=stops 56 [0xdcaf0889e57a27a2695e3321264fe138fe106a5cd4cf0889647841a944b33f0947f1a90e12df08c7f1a912d2dc2078c83aef040f13ac2078b999d611cc43c4eb,0x29c2d2bf0ac8a4af2299057843b12bf0a4ec4af1d33b12bef11495e105f43fced08e7257ca2292bc8a5215e452a0af081fe12667de0833267de19944d33d135c,0xc38e1f41801c3a8330387d0412f74770473d2bc239d95e1027dd19e1033a3ac211794e008bca7084ba5392e8029c212e95e29230afc2f1fc22ac91e37230af2,0x18e6cbb0c2b2c0f92c7061dc1031c3a831c1973e8372387d060ab3875063990fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 412 768 [0x80a9b15b8c26114ca1abaf0d823bf2883bfccc8913184f00c1080c4298ac49436cac6110308a211df815024a0d6929af318b63bca2cc4190dcf760ea1924cc88,0xa36cf82108a24571097b4511bc114d7362e21817bcc6b70efc531089a91df9a6306c53109ad89064241f60d82657e5c483cc0aa453295b401823d490499327f8,0xe913d13e0a1861a87503e9aa3463ac6407d0549f065ca227c106107c13c328ea4f62c2111eb548ef4e4a4f42059918ca724ea2b399ac1311262288531274c971,0x679e77c64c7d4e2550b320b399ad20d45c65688b080fe509399f0477a2a81fa098dac9f041d]) (by decide+kernel)
def stopd7_3:=stops 56 [0x61b90589f6182ac2c4eb0cc02c4f90ce825d8639d2ecb21895e2b25861da13a10564cf1bb1fc274e6c9f15931b2f42061593ac3721593ec30558ac9d619cfcbb,0x584e8619736c27437236c27430559d618c6cbb09d0d90db09d0c38db09d0c00eb09d0cc0fb0b11856848c16277960b118768409f0b133c274205899e1030589d,0x33013f2c95840c13e65840c13e758609f19736c37209f36c305584f9d61827f21b618704f9b618004f9d619804f9f61956cbb09d7430c7584e840c6584e840c7,0x1824cbb0d70c5d862c26675862c30eb0caba5d860ab1c592b0c3765d86e400b256103302c95f26058fb0c398164e43160e73ec3086963ec]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 645 788 [0xb5dcd32848dcaa916bb9a7b56f95999063dcb69c92c259e290ea48ae913cc89c8332002830e50711a9ea0e25fa30523dcaa04aa158f75977820c24788ef820f7,0xc9df32849e1a21de212902ca49f8d3dcb605a0aa4964290b14444f4b211ab6b55a09ee30590a3dc3acb8162c941a9ad1df0617b85b02cafc64850da6294c5548,0x95e79df10c479658a411308b0bdc2daca54980580ed54b0ef2a91328a4be20ac67ff92d856564b2c4132cac038802a90db1606f7904f481a9550953684486e7b,0xb59f619140c55a5e0a586107c13c34bdc4ab41b086ca12733109ee8ea07e8c97b895683cc44c420ef4db44c4398ef2aa548ac787bb149884e78541abbd5eb0c8,0x30f88c8aa0680fa7d108a203e9f410c943e20ef4a790f8e63bc6a7516a07e3d08105487c65c3e1a6fa221f16107c13f27521e164a5413d39290e8b20fb156c64,0xa821c2c1a554e77f1abf536d50d052c460d4f520db604e354b6cf162d498a926ab9f6e58b72aec5b6ecae61b6dbf8f524d0ffec9a0ef0db54b411d119b72c1a3,0xe0d99ee07cdb97281c22a41a218fb55359343e5be52aef45c422a41a92bc13ed56d64d3275b72c1007c1df6ed5fa9bd0342a30699e79df4a4ac6f411ab5b8d5f,0xc8a623b]) (by decide+kernel)
def stopd7_4:=stops 56 [0xc37e5dca0818eb0c2225dca0c00eb08a031d4a030499f4a035c31f4a03423c94061973e9406e47d280c15675280d90fa501871f4a03003a9406607d045018eb,0x20f9a41981f21839cbb0cc039cfb0ca725d8660a727d942862eca143303ec30869761980869f619809f9d61980b49e61980b39f4103463ac30e8c7d860118eb,0xd6a7618bbc350c5d847450c7586c332ef0c43176103303ad80a09761980cb9f7c981761b9303ec3055b03ac330f47c866190fb0c3981f2187303ec3006075866,0x182aca24eb0c38a24f90ca7a5de1b862ec2062873af91439761871439f61801439]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 862 834 [0x3dd208b24564451de5512a7bbd72323dd82b2f63887bab1c4108c28447ba73328ea58c2c223d6a90352e9c94b144c94c9923cca725802b25948f2d58244cf65c,0x1452e13fc3e0992ed992e9130c77d921ac6e79df5612e82a9d558950dbd632cc24e6cc13dc7ae48fcd6316589eab281c47ba72aca6bc9ee3540714c4592212e2,0x9acb38c58b2c4d95798abbe6aa70a5939e17d8c6d46d0a7108348b453453ff2cb3219496efc935aaeb291f92cb18ca796b2594d690d956c9883eb5fefbd253d9,0x2ad227db7fec8bffe6b10613bf96619fdd11e2b04f3dffe4cb3c7e4ea45502156913ed9659d5b51efe439949f7dcd5cd327ff2db017afd5b9effe3d27dcc37ff,0x7f08a108589234a64d6594c94485a1af25965acfe6be6fff24defe6221dfc5323c0f81f25857ab0f89669e6a769602ffcbe7bfbaef82c620718f74880f6f22c4,0x879a9511fff1e9c96b286c96cf918a351b6a922a1ac5ab3131e470ce683b69822292255e7bff8f6faae7e2029a3d3ffcccc72585f1ff97f0adaa4db435ed0bed,0x9a8608b788553ff32df72fe3831f9c08c7ff407f5e4ac1d5eb1fcf2fbff32df752d10714d8689ec66eb325994f3d7b5c3517c2a8894f717512cd39ead2cf6dff,0xc868dc0995acd5106a497dab44c864345c844684a2759b685f56ada7eb7feb90a769ffc4998f594b2562abea49a59a0c85aca1ab80b46bd6acc413636db903f1,0x8f592fe597ff42f7d65f3beac5313ac13903e44a17c10c511df56ef477d9211e92ab5c84572b9459a65a17ce34eb52b55b52b1abda5bff0dfb5304e8dd681f5e,0xfc888f10b30a42f9e77c43263fffa3be307b8918cb0c3196b05de87ffee2778559c42bfb8bd8c7f3dac18f671ab6522b10fff4c79910c081aa445f6ac4663be8,0x13054a20abee24d7886e821c]) (by decide+kernel)
def stopd7_5:=stops 56 [0x643ac30e0075861352ac329f956103083ac372107d860ab1075d60c5d857862ec2520c758632f2ec2cc3177483723ee9060ab3adbfc7b0818a24eb0dc8a24fb,0x60ab1c7588f861c7c861c14275861c10a79e80c59e80c38f30ce065d861c84e7d861c21a7d861d90f90c387a4fb0c00504eb0c0065ceb4510c00eb0dc801d618,0xb0c157e8eb0c63e5d862e12e8206c875860abc87586f590f91eb0d90eb0ca6e5d88f840c75b828f663a3d8631d2ec47c30559d61030e3ac30e1413ec3721c7d8,0x17830559d6182ac65ceb0dc82aceb0c85255865412ac206f47586f42827d86e5e8f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 710 948 [0x8ef8a5e1dcf47a748148d2fe582da40876feeb4810e95a31ee0773c08cc04a3bcefdb84781dc704b81dbf320be240edb9ae11ff9cf6b8533ebcb6562bf0ffff7,0xa2497c0edd0b583877fc27dd5b880efbbdc9703c0e060effa5e1df716e3d226a0e9477c03bde48f7048779c77c60eef83b8e62fcc6218775d6e8da511df041ee,0x8e78797d96097ca81d0d03cae186114c40793c5f11df561f681882fbb6a41332d103c8e4878fc77c3c6e00f178be1e270787c77c03c2e0f07add0343c0e0ef78,0x149ee6a0227df9fef28913d21d68791cba8996081bbca079dc85d445b9885f0f17818cb0528ef895822f81e6f279e77d5cb83bc674a54f343cce1db43c7e0f13,0x7c07b5c90f6783d8e0db403d7e0e343d6e60387a7c1e7f2436443d5e3be7a7ff481f1b612f87a9d1e1e9f256b968d7e07a5dffdf210f4783d0e0f3f92c6f3f2d,0x2f0f5f830f57874d0be1f1765a3ee538e7686bc0f87bdc3e0e499687b9c1eb707a9c1e8f080f7f80f7b965a289fe9281eef1a695f81ee76fe4787a1c07cc487b,0xbb2e12cd2c81030f6f82fba69af485da5f5d863c3dae4e5c35f87a5c7ff23f9f970986fbb17f2d103d9e48479ffcd4443e4e47b9930d0f8fb2d1e781eef07b1d,0x6c477d860389508793c346b1ffc3fee1f572b407d3c1f477ba40fa789703e8e3dc3e7e41f0f088881f3714477d83dc4444e751e07cdcc5f3beac3dc03e5e00f7,0xcc289ee55a65c207ddc861442f9e9ac0fc783f0e0fbf83eee625214fff3be07dbc1f674b890c7ba6de673c3ebe561f41cbd90c17d59970fb94f70f8392863dd3,0xfbf1df2f940fd380fdb9203f5e449a246144407e3c5f3d0fb380fd389b57612f87e1c1fd6c28eea21f9f28f94879ec28946fbb3abf2d12f87dfc7ff107f587e5,0xa3bcefab04c2fab8f65df02f81fcf1ee11e510c208b79eceda5fcb451efbeb00fcbbdc3e4e97ef87f1c5f03ebe03e3e97041]) (by decide+kernel)
def stopd7_6:=stops 56 [0x430cb9d6194d4bb4510818eb0ce0e5c862df2e4316f976103723ac372847da28f22ec37239f3af90cb9761b92989f619c04bb0dc8434fb0dc8c4cfa0c15708eb,0xb327c274244bb09d2c30cf09d0813e67844532ad14f0ecab4530055964830e70c26655861855840d08ebbc1031d61030a09d618b74bb081865ceb1411972ef0e,0x84f8c23c204f8833c2bc27c9f70d1fc22809f33c27c24c9f70b1fef0409f33e50409f33cb04f8c33c274611e13a10419ee123f84ed627c27425233f0f47f09d0,0xb0d696e1041ca71c20e5b8010729c41ce84b7085824ccf081ae58cf0820e57]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 606 846 [0x8c25f0fbfbff87f58c1e6707d77c4528a5bfa3fffbb31821fef7b8717c5fb1863ee214b07f7dffc3fac0ff39861879043cae03a5e41fdf07f5defac15be4a3bc,0x840e9fb9e1bdf07cf4b287dc77dbfbb074c78805c0803c9f72dc77880400e48be01d3707fdc07fbc1fff307c3fce2ca1f7b1843dc27c53cf0ffbbdd9d5e1da75,0xe82f9ee9b601fcf0701c184277c63ffa438c20472b28203f080dc997101f9de080dc200f0910179de20276b281e6f6617cef8849d650400e1081897890403eb1,0xd081bd6e1a87662497c0ca7b88103380fd38102f90751c0c21e250377a2d80815c7b8205707e7c1e9701e7747b3d62bff97dbbe204f6b482f9ee92d9448805de,0xbf082dc1d57082bc1f494440be100f803f5e0f7b83c1e0eeb83b2e0eaf8355e680d0d4f8a54e2aab1289220a70827c20970823c1d570821ddf103f840ee2893b,0x1e6c182adad9a1b106f841ae11a62b4fa51144210c8d881bc020670801c01fb701f2f0785c1ddf3bc3b7e0eb387ed41aa71449443dcac059debbe20cf0831c20,0x48420e10778a864e94e74c182ac0d82107020ff05f9449f7041fe2fd81323d09d28409107b87441ce3dc15b0c41deb7061d23d290ea4a0ff80839c946b48dd2,0xd7944c8991889fe20424e040849d98211f20afe62108f811b097cc6108b8629af1a4945686f9b0422e2895a0c1310b325ca240c1669482a9a1bf3c7536e210f2,0x482137084bcaf312b56084bc842972312045d75e50d8845c90617bf5c2d995]) (by decide+kernel)
def stopd7_7:=stops 56 [0x578055f2bd416187704505824d0e08a035cb21c114168493041072b841f217c3841cbe0020e57083b8797c20e7425f045020e7708384997c1ae20e5f282c30e7,0xbb0a12bc6ec7a4bf1bb0057961030ed0958b19e15e10b19e1150caf2c31657d22c30ed0858244eb0883257968c30ef1bb8c5f843a32bce8c717e74600af08abe,0x861da10b84b1dc1151caf08585bceb08e9257961cf2f471618768509608539c70429c3dc2682c73e80a12c73e208e2fc285d1caf5451c5d841bb2bc6ef0fcaf1,0x386b4e1ee10e04999e1035ce19e5861459de6425861de58618c9de8665861de11d2caf2de]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 582 1062 [0xb61e624ad99024e618105c0ac6352adbcb8c0cea1810fa0457a44fc86052afb62e4302650c2217115bc15b08cb10a5c8c2a35360c6566322141376f6cc6c651b,0x66bbc106448adc475697c420566c0a0e282a274613fd0419f789eaded9f03ab60de62113fc49166256b312150d911759f04a9b432e24365235a86d8b02450dc1,0x62920885d7ea8dcd65040aa51ed977c56fae41a937b59810ca82b3936d86461876dd317c46e41a9393599156e848dc8b582a746b3626fec93da2891b926a6dd7,0x115f992dd1ae92e354712dc5ef056fae3a906ac68a3731b702d8a4642947ab9ec20be202b210a4a7b0432ec2484284e90745dc464260ca6411047b4e0913d05f,0xf522fc22fa22180dca6ab608a2102b1129a1f1025690d4da1f4941546f5c74aad6584573a9bd0a572133ec0deca22bb54d144bfde0951e8880a88d7b72c35441,0x46c3fa10d8262b6056276fb6b7c8ac4edf6b24da65aae7a8fb4685add42428d34f6143c5bd944205621b5c750fdacd88900aa3db2363121baf042fc2658]) (by decide+kernel)
def stopd7_8:=stops 56 [0x451fc25209333c2cc24c9fc431fc2280913ac24424cbb09483f4ed0b30fd2f42281ab3b86ac24cbe080824ccf081ae08cf08e9a57a84830ee507061ce35a70b7,0xc3b420809333c206b8833c22880212708a2b19e114563bd0d47fac86a5fd60fd2f42281053b94401053d9405d974a062cafa4a061da102cd41de1665c6a0efc,0x95a103f424ccf081ae1fa678e0fd09337435c707e9ba383f46b4fd1ad1fced46b4bf1d1505784a01266784502e2778b884993ea05c4eccefc471fc23a795ea04,0x1525415e10a5c24ccf5612972f4714b8499baea21264f84801fa77840fdf476c01c1fa7ec0001fa7687e89a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 414 1079 [0xf896591d43535ed9ff048cea0ba48ea108a0ff488744b200afb8bfc1186329320ff89060a94379913e590154ff229b3981f14c974910a67bd810c958932360ac,0x17e324c888c1066348d4aa510079c1b89d309493db2c9f29ecb227612015612246b6ce64b855486e02e007dc0d43aa46185fdec7b325425055254a84aca4aa0f,0xd94b68753f36af23362751ff62c836301548bde3098a21dcfbc5c4890948742a4b0922ccd6083fe25930e8bde3300d521551d405d2a1b9ef2b3f9000f385313,0x354190dc5698a641588cfb22d8933ec8b62413158911b0f69301b5ed8367b28aca2b24c4aca2b1308]) (by decide+kernel)
def stopd7_9:=stops 56 [0xa11d54af1c74a5fa81c30ed503861de106b4afc4d1ad2bc2846b4af0d71c35a6f8ec4b2ec71da8499be3b124bf1cac65fa81c2b67e807532b401d295e006b4af,0x845653877ab2e279c3bd43888c3bd40c4373bd41468c3bd40c2593bc604991ea0604999e1ae308f501ae30cf08a04bcee510061de10e94af08a056cef51e861d,0xef0822270ef1113253877a43830ee0820e70ee487061cf7820eb99e3ae7061df8aa3f92f9c1877843a738779d3e299c3bc2174c833dc4c7f0948a64ed398a257,0x7062cafa47061da102cce1de1665c670ef0948e4849c2cce483dc20489c3ac20ca9c3ba31c1877ca3830]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 378 1098 [0x8c0c37bc4f1d35ce405332f69f89562c221b9bf79f13229ed2204ab11b0f04d6f312ac5c3651281856c06c3688f30db24b631b5ef6f79ed20d2ded01b64098ac,0x66b9f12c45b900fb89a936946e713f4bb633fc33e9d17458c6c8a821d362e261b39f184ceb0562a350043e13f33ef0b6244b89e27290cbd944ad27e6e7b3650d,0xb7a056f482668959f652f18079cc1b58d059f01a9440e88744b20a88c835bc6482b7a41b3182a9f9cc4007dc898bde8b7a06496f40c90aa6fef3e754a8d9f4b6,0x323748ba00fb90352a8c8dd22e7bd64f684151922c8c92de631203e01f72640ac12055334c82]) (by decide+kernel)
def stopd7_10:=stops 56 [0xee142eae57843312bccc4284af0010a70e71c00214e24e66200af1d138578417138778b89d99c3bc41c187684ac70cf0958e1dee2b58bf0af0870cf0829e70ee,0x738e0a10853893ab38e08538938e5630853dc72b19c3dc268387384d038e24fa0284e1cfa070509c49c70ad9c3f470429cc89ae81c73226a10a7321ee388bce1,0x11d385b8415b3877fa3830ed08eb6578416f3875844553877047592bc73ce17a3873ce1fa38e0c3b471c1877840853873841c10a712711f1c10a71350a108538,0x448eba759469c18779c184b2779c18516779909c18779c198b277e2b9c1877841d538771c1920ef0826e70ef13743f3877842613877403830ef]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 332 1111 [0x79f4324a3091745bedc2a610997040c839e246e07de084699ef6af4440877dec499ef62de0c92de819230d506e917cb0fe7b40c01e730d58ceba4a4664a2b618,0xd81bd8d583db244fc6a235fdf2e7bb7954b0c52ca7f91800a396bb5a27bf7e52b00520fde7b4def03815664007dccc15506840664646b8b96e7bcb116f4bde90,0x50a966995ef45bd399ef02a1b04c5647956f4739d309ae9d61760d9ed0a67bd815a640ac562616673d5895cf36154c92a9d53f5a8c941ae6dc51570f6973c41f,0x298bde2a3fa4926dd403ee22db758dcfab6b007dcbd8331b]) (by decide+kernel)
def stopd7_11:=stops 56 [0x837a90ee08a96578e4830ed08752579d485095e9040c3b42564867a418b2be924187684481227584d8c2b421db91e1369061da10edd219e9316caf5694830ed,0x105f0218d2fb17c634bec5d18d2f9d7c634be0031a47baf8c693f28234619e104b4234cf0831a478e18d27c204687099e5d630af2311857842318067a4f430ed,0xa3fca18b2be5521876843232bcc8f18caf1ed3232be5040913ae50f68d59dd2820d59dc11d84af941098ccfc611fc23464833c221c91e390e49f08d1030ed18d,0x250b89d999f2820b899f2840c3b4214795e51e00af1ed28f2bca3c7f9412b19f8c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 409 1071 [0x8462e36095a3b310118b83689835486edef3f6e298916624656e532511bfa4b2f6298bdd28562ba06f65102493106e67d7b36c989481327f8cadc1318f667c49,0x823273a94ff24c8c11938158c3a298902621946085704813120451e2885310c231f02368b621925108c7c30c2b7116c4512b57118b9229026d81bd9d98b08b69,0x248b325c37a4af862426b48704824c90fb6607d0267bd81325d144b318465e3608cbc0ac1d4698912624a7b5260715a4a278b32db20e8604f46d0c22de627a59,0xef047bf310301fab76ac4468e108cfc96f628c2546b8863c411a38bf49464c788c9432224b8275fc825124119f84812418a7a80466e3ea148547d42842982337,0]) (by decide+kernel)
def stopd7_12:=stops 56 [0xc7b11143b2eca44c94af1ed2912bca444b4b795e8619a104b7d19f2820b599e2d625a5b9498e27f409696f28744af0822340ed111325a076e3388897a11d8caf,0x4384b726518568454d2be50c29d3be50c2e73bca6c615e25a30af9508619e10a4c8f0852708cf45756d2f47b55acaf56b12d2dc444615a64aeca57842912bd0e,0x78449f41153caf08ece578708c697c33631a5f461811267840e108933c8ac615e108ac41ce2da30af082db00cf16d0852dc20b68839c20b68239c20b6c633c5b,0x47692bc40c0893b425608933c22a895e31611257d2181127685997184499e102cc224cf0812211275848ab]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 503 1129 [0xb0de98038929ad99005dc893453a022f0540a818486d33a86605d40731a92931a091b36e326e0523a864b262b302a1ef1204e40df6f14c574e7de93787483de8,0x1178a8465d4a14c8cc347311868a126b2fc5316b494d6803f1ab25671b9f4abb0250ae53de513928350de6413991848c1557d69c8ae01e71ed16f0b7136f046,0x845fb3024185328b50565f22ccb632060aa15a5745125bc0de65387be7697e57b3777de7b663690e8b8c7b6744a0746c04f63279f3e73cdc043e4fb4e9460aa4,0x22f211401078114f72880fccca04203c606184f62324c22d04098acaa536a413182a306e25bdba6464eab73dc7417cc63d86e1540982e5192eba2648a66b6591,0x101e08484301b85fa556a3d420155ed1a62042320c9f21d74db8f90826203c103504c2a94403510022f06514c8240]) (by decide+kernel)
def stopd7_13:=stops 56 [0x11db4af0e11857840e1f4678708de97d8d23f88f840e133c38499cb7d01c25b87089a95e33630af0e176b2dcbb47f5735712f600c08933c2149c033c744224af,0x2a56e3888a97b8de22a5e8ff8c2bc624615f8da3fde8c30cf8de8619a105ae319ee323f841bd8c67048c4ce67e358ff1840c3b42bc2461087842ed2bc017695e,0x76840919075de08122758409150d3af1d42449b43d09126d0f4244bb08122ade75e3984897610245dcceb71b0912ec2f46acbe1391ab2f823b891e11dbcaf082,0x10eacaf3abc772bc2520bd3bc2cc2f4bfbc31657dea430edbc1665c667de081666784a42fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 383 1136 [0x840989008f7c864a11ef993ca21d193c10b318e733e215c4c2e7ba021f22880d847ae1208f5c540a6b528131662cc5989024c53592667316621897408132de08,0xee042cc5ac4fcc408a060953132cc56ed2e2480c581312203104b023dad7745d7b41b10baf606d917514c4861d11f7908fbc08f9d98908f9c8047ae3d429935a,0x121b90977e50486e4090bc50de0689311ee93bf3120120780484e0483e114424170c20ffa50903c08530480e677a047fe0be8107fd2535a011fbb31020ffa447,0x8efd0c5107e24571ba51a440081cef0de52de925e244f3befaf1223920551a786ce89cc121784062042ff0486e14c406977e0243f14]) (by decide+kernel)
def stopd7_14:=stops 56 [0x1feb17eeee3fe3e8fc31653a578c5e3d95e3178f257d21853a72d21853a76d2184b272d2184b276d21851676d2185ce768598c2b4b8ddd4af18b9057d21920ed,0x63ca20fb0bb553107585db0107c84ac20a6792d88297cef3589fac1765d8578410533c414804be0af57527c2bc2ecbb777ac5f8a78c2bc53c40c3b425614f33f,0x4615e17a20a5f09c88297c20a10a5b840bb2ac2ef204bb0bb1e52ec2ed54cab0bbc85d85d8e2ec2ec01561768e25c85db02e42ed817620a2061da102ec41d617,0xef640220ef0af08402210f0af0958cfac4025f8ae8c2b55dc7f45917c2bd1649f4591fc41]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 536 1160 [0xe7129ed1dfa1d288123f85740cdb2da90123b8183d891bc0982467324af6810df08801178122f841d45fe49a346cc6a501e08477e0c09c82634680915c204e52,0x5a4a249412478de08d609e92891f7880923c914f74e204c4227faf684515c124392bd8921c8d3121bc4e27642760477e089ec45996e810022f02047a822ba061,0x23c5124be73cde24bf30ff125784fba37881253bdc9711bc497e15e3d30925deeca0210d6092092dc6f128629ac4e9451bd1125b81092bcc24a70927c90925cb,0x849be29f788250f03bc4a0e127f9093ddeeae24ef3bc808444be3ac378939ccc0917c49be04c4849ae49cf3ef157ccd6240931cae257b0499e126380de24b709,0x943c084a0e37ca6fa299ad1f7883bd2278c8fbc5bdd2584a2e127f90939c0cae63e3ac6598c6f3ef19704c47de20c2f704f286f29cf3ef1610c98f571de9128b,0xf094bc964f1b3107e25371b894bc92918252f01c42ff40989909d9309f310262120947cae0bda114423589e94314d6c218d692bd18f712939902410251f7de20,0x16f4b278253]) (by decide+kernel)
def stopd7_15:=stops 56 [0x758cfac20619b5840c3b4256a0210dac22a5e8425b10778425bac210f459ac4f8578c23c2bc46419da15e20619a15e2061da15e128084342bc454bd0840220ef,0xa20efbc2061db0040c3b4474416e104e441df90e3fe428fe3a220ad0822a20edac308fac30adacaee4fde0958cf095a419f582f4bf082d758cf0959df4cf084b,0x4cf13b1c26a6789a84295e3a391657e448e895f78744af3b377f2bca3440c394a3440c3b516c40c39516c40c3b55e440c3b4c8440c3b61081876881920ed0817,0x4ecca4be7831fde0c214bf45d1f84ed174be45d1fc285e04af4450a12bc008e91e384d421]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 414 1189 [0x4c25676bc651244abe04d1a413a53bf42be7575dffb4257b78c90103841948ae82a77fec15c4a8e056d4ac82f69025572710953c22381012a792c25471975208,0xc054ae812c387780d27b72b528a204c12c396620604895fc095fc07cc429884510309492a10957ccae0d40bb7da06296e25670d4d313ed095dd9884ade04ade0,0x5cc0dec4b2e04afe4f28929185c7704b0e4060c0087c84191a30963c75a9598984b1ed78ca24a4945740c981848bde34b825770955c24b31412b784a9e48079c,0x3002ee10e8081c4988a21dc10f78906516620416f450c34f68539b85a212d38cb520b33da44c47b04842b8967c09890c24133d944993122dc010f861f3104896,0x6b4a4e909284e25662042190262cc451081]) (by decide+kernel)
def stopd7_16:=stops 56 [0xf922212578e10918769d688497c8ba2125f11788496ef0a142579dc85095e77210a5be478fe1117caf0a145f2bd5ec284af13b185789d8e1876e468ffa15ecb7,0xca4ef0a13292bc70509949de64e3be83272dcc9c7f0a17872bc2848bca70a122f2bf411796e4ba1425392e85095e17a2125f6498fe10ee4af1cf1092f4424615,0x841c5ca7785097295e38284b94ef5671c5ca779d68428ae9ee64e10a5b850abe95eafa10a5be8c952bf42bb96fa073cbdd0e2e57e81856e81857e81c30ed0838,0x1cfc9d2f473f26cbd1cfc992f44bc214b71cf0852f4214615f92e10a578e0851876]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 374 1205 [0x7b16600f9d9a0041e0409895996cafe6242360c9048c52dc1d49aec0071c52dd31457a410ad8a2b172dc158273e0848022f091ec2a01334022f2415a04325e61,0xd830a267b4510262288f69091b0adc6825015451925184dbeb8e8fb896e6514648d9486fcc40b310d9f63de09c10211265b13c108752200f3861315fcc42988a,0x52d350ae261367c043e0a840c82db536102054da50550c974cf796e650c910c92890aa66f8302739886120b890c24a20042ecc4842e24309289843264da69062,0x157f310abec461bcc4c25596a6be88c4]) (by decide+kernel)
def stopd7_17:=stops 56 [0xde97c1200de99ee463f847972bc23ca95e3d6f26578f5bc895e11184af1eb4612bc7ade3caf090099ccf082def1a758416f78b3ac23c495e1201dd99e384749f,0x225e5f2bfa2497a272f325f7a1853a76fa184b276fa1851676fa185ce76840bdf467a31fa2f4209cfa33f27c7f16b18568416b90678416b8067841bd906785e8,0xf94223a5b88ebcf96f00475e7cf779d11d27c475e6c9f2ef11d23ef4018678411d23c24023333c24012f33c56c615a3b230af11d1d92dc4e4615e104e6119e27,0x2f4ef4be4654632f42f5614be5835812b45f4615a2fab02569308c2bc8cc615ef3a23a5b88ebcd96]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 419 1209 [0x2198477e51661b6b61570c53f2b9c0f9ac4f34c0aa33989874600f390c9b315b08131080de62040810309e512751440ac3208d33dd856261144298823430ee62,0x5dd8c2a67310ed8b7e62cc43a532212464c6ccb7b0d8d44c09465bd82621d041b10eab669880c710631a94b6080d88c131662049fb5a8b59584221084e5001f7,0x2036867a10748cf481f31589056078c5c120b8c960a9a6242cba2cc40c0987796d2462b24c8c1302a228ea0c0decd49ed0a6214c4988c18e74bea2125582b31a,0x114423589e0ac0e205ac4f10eb007e2ff42b4ae8624c40836cbda56510e826]) (by decide+kernel)
def stopd7_18:=stops 40 [0x1f8614ec83bc6173c83bc4bc474b78432419e104be419e10476119e26e30ad43f3bd2bdc944dcbb1d33bd2bc74d614af205185785e8c2bc205ec233c2f44bcbe,0x8b64b257e5b8c2bdc74615f96a30afcb31857b8f8c2ad5e4a2cafcb11857e578c2bf2b4615f95630af3212e72bf2a4615f94e30afca51f44bc615e3aa30afca3,0x198230af721185794694e95f97e30afcbd1857e5d8c2bf2e4615e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 356 1218 [0x3758da6d2ae248155745bedc4946cabeb046c2deadb11e57ca0071d098906d14e722d76d74d89f8907b04cff7206af1063de7f225798874280630a996629ac4f,0x6c5c4302f62988467d09283da429994252cc432571d185c4302f68931257102623d94420dc043e777ff6931b9bf6551dc8c24603aa45325caa8a214e630e82cc,0xdd32aebda044993fcf60988574843a24ae2281f88a7bca48848c99d04ae819cb44fd0255c0dfbcc42b8243a09891368204c628155ec5729ec4d9f39e6e9f61ae,0x14c42060a344a04cf60350598cb5]) (by decide+kernel)
def stop_d_7:=((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++(stopd7_7++stopd7_8))))++(((stopd7_9++stopd7_10)++(stopd7_11++(stopd7_12++stopd7_13)))++((stopd7_14++stopd7_15)++(stopd7_16++(stopd7_17++stopd7_18)))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 (LA stopl7_7 stopl7_8)))) (LA (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 (LA stopl7_12 stopl7_13))) (LA (LA stopl7_14 stopl7_15) (LA stopl7_16 (LA stopl7_17 stopl7_18)))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:1048=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 749 749 1048 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=1048) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 56 [0x8bf0c30057861882dc30c116e18718bf941865f840c33c779e32d2fccacf17e18616e5f88786197e1025caf0012e57b938fe8823d843ce8ed0079d1da16ee8bf,0xe16e19a5f88786697e7b31cbf3d98a5f8422d2bc8b6417f008b4bf0045a57aaa8fe1030cafcc31fc30ccb4bf32b1fc30ccacbf0c3905f861c02fc30f217e1863,0xe10f1de3ce78bf10f1e73c7f887c03c7f887803c7788785b97e109a4af269905f802692bd1147f0819a57866e42fc706697e00334af0cd105be648fe10f0669d,0x10f105f887822fc43d0b4f1de21e10f19e21]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 832 752 [0x3a645f2f0458835d9e25183e8f4602bae3a0620623537fb98c0bc7505089d55cc88450311eaca291eb21e621644afeab5e82037bb8a62ba2389ca24098b33d82,0x2d601fd2511b7e4c871d5ae8ce623d3591a3700a8d5aaf54061bc180ab9884e12f15b10eca1d48f32ab99150459946ba28ae1fe7c88a6be44f41ad8924725816,0x56108a20382c854772d91d35ca225810c9adb23a6b864d6c271d4c5112a88c981315c4e3ab5ca312a89904c571d05eaf1d31254104e23d613b6474d7cc632532,0x18109c6970aaa79928cdaee8f50ec8f6c0bc758c880e23d04206aead73a8b51eac21d01cc6332e8a420dc101be6b95b71088c133d1cf104c63dc954625c1c8c3,0x62348de3131885a18c31f4389e1862469bd0c31111890e008646291e2ba53a8430cc7b8933826309cf65c43b2ad4f44c34d15d429e153d06bae3a4c026ff413,0x97084a31bc53107a1cbf3b6b8e86e10885e043794611e948c5989221c2139c4ae8629ec3794618708415d132bf10ef4aba1c2104c0c406f05714c4082a350aa9,0x569bfd4673184aba81434a25686b97961caa929da923557f2512369262185718457d652323092535b189a840c6a7ab31926f830653f31190394661c311791649,0x4513a066c85f82415ca27b4c57131445bc63540d5f128da6ff48d8aa511380a56ea91a6ff4a0565f19d50325584a]) (by decide+kernel)
def stopd8_1:=stops 56 [0x4f800b72bc2dc417e082dcbf0b7485fa80b72fd10c2dcbf4471fd11c2dcbf9416e5f843c16e67843c16e77803c16e779e4432ff3347f10f0847e658fe21e389f,0x8ef12d3c5fca1c78ff9400f1df99e3f843c90ef5211fc2283c779e0932fc35cf17ee523f840e93c76a0f8fa102dc8f0816e5785bc82fef05b97e16f909f1c16e,0x29f3c5f9789e2f871e907f9e0852fc4ecf17c00f483be0003c779e1352beb1e2fc2bcf17e29e78be0008f1da31278be087a31de00f463bc384f17eaae3fca087,0x80e017e40678bf2038078ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 731 800 [0xbaa069bd927cbc3f11f16afa205eb5432a85a5127881823453da262406c48a213c123414b8876511b40eeb211f132ee61bd1262b76d0fa843ad98eab6515ca7b,0x289f04453d44f8251019441b42754cca13a74c5728b39a9796e93231646c9ae84082dfb913ca6bab6d914c64fc81ca26164483944c21beb288cc884897bca2cc,0xc661d89580563f4467d281d30a647943b432cb01bb29f84ea95f4ea13793f0bd66a7b554151aa0aa9a632038a9e91ac944b7f6426f8988c437cc9424d28844f8,0x3f3e21a329af47b288a0bc0d9af040981c43b4c982aa11dbb266bc4153246330546a812ccaa81b2a9af32819d94aa8c01f138308421d94ba91e5132305928ec8,0x2d34c0aa7a54c4093e204c43b66133681f28c9a1f28196bd0c8773e8c1d93e87603597a29ef9f9562286e049a237ef62d35fea3398c126ba81934a31686b49d7,0x324e0ae53207f69d258a810ec6f669895a5ec4192990daa664166306e1b0de13d82714c4a3048a274984192304f05713e62b8262ba2041138309bd0420da5ef6,0x109301f25182435818ba444699904099ed06d02afb4791dca4e2f66d74e63]) (by decide+kernel)
def stopd8_2:=stops 56 [0x71d33d20ef1373d20ff2053d20fe0bd3c5f05e9e907f3d0c82fc89c7f2273c5f913c82fef043c778be9e2f5cac7f0900f1df7a01e3de01e907bc0cd12fc80c7f,0xf4657e6b8ff9aa3fe698fe103a4e1de70ebcbf295385fa918fe103a4b1de58ebcbf2952c5f860e92edcbc7f3c30af087a11de3aa78be72d1fc21e90779e8520f,0x9761e318bb941e25d878a42ed407897662e37e748ff9ce3fe728ff9c63fc03af27f3847f0852a5794ac827e014a93e52b9be57e6e8fe114a4afcdb1ff3647f08,0x398878]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 802 833 [0x2d1d56e07c138210ae3b9296c61988f10844bd1e8463aa1a316ba6867a30d4ea5b599904c4513140e29895d8209b29bd94d6654c614c426a315663de5033a66b,0x1b06139ecb88b4453f2d988131314626b680e579c35db94c47a4631680b11f86bb6ccbda781c1310ed301f0388d8364b3c65cc81c93c4d8267713873854a23d3,0xd9935230379894be5d23fe153a89c1aa9e1c36213a12a077aa2894651b27b2e21d807c87940e30c6543feaced931084f8d8a0732ec158262c81f2e641027871,0x18a5c4556451931a6f3a7744d3717b5d72d7ed571dfde621d34c40153d01a886ca28861de4a31eb14623ca73e53020686c13e0b434a5e2b6ae6e0353d05aa7c6,0x8235826207f362eb3038240fe204c6104bb047923130b277c131840ac60acb9d413130bc158d463be12e28c112e77d1464212b0455d69823c8c59e9df41af231,0xaf0da8d3b63d1d1308a7bd933b8324298948a2988c3604dc448a23b888cf73358214c4503f230c211b311dd326331e9186498a335e3ac5b10a62c83f8a62b60a,0x7bac4fe4531de22c6061854447756c45512aa88a101e58eed9f14c4acf4765c5ac8f82b3d1d610260741ac13b988444020991a04d1f6296f303821d81d66229,0xc96645e7a284263a26e6b149710ed214213293]) (by decide+kernel)
def stopd8_3:=stops 56 [0x8d4b9a97e8963f8d4a2597e35308b71a9905f8d4c02dc6a6017e35318bf943525f840f12ac3c611761e320bbbc1e25dc00f12ec3c73b4bbceb0f12ec3c5cccbb,0xf199844f8ccc82fef0cc93f78664bf19944d2bc665cdcbf44f1fd13c664bf199485fa81992fe50cc97f9e63fbd2c227c22c395eb0f08b7cf11fc20d495f9de3f,0x103fe41de3a61ff20ef3b11fcec6417f78207f9de2fa1fe5eb9c8ff9ea3f87087f97f28207f9de25a1fe5f84481fe7784501fe7787f84997e11d07f9da10664a,0x103ecaf001f657e7c8fe45237e7b8fe]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 774 865 [0x22553aa770667a8a48c566a1ed862cee2989df917a8f8c0c2902ef47ac47c35c79e8a40e46604cd68a31d5a64426b47a28e2319109fda4bac82631d9a64226b6,0xc422304cf496c4131652a98846072910659108a20382c8947c9316631ea46cc422c36f06447f310947c13102667332098908a0944070ca46464d335fa0546a29,0xbc0da4b709918b2301bc8928c0de886f8308f43692098b3166204c0fc7432c47284774e992e1e9186510a62f5802a9750d4aa9191498a225b14c30ee0981fa6d,0x40cea953230f4751447a84061b49664326f88188c8fa1a8210df32251f060d82c854aa51214c361e8ea101e44d98864df10309f9114f4744c20437c1b2839444,0x26bcc34f530906b19244e85bc0834a7d438ec8f619930de6dc30dd7c368350dd08a1bcdbbf69af30d632298b5036078ecc3441ff01728d52356109b1fa0549e0,0xd83251fb1906004afeb481c8a07306a2985528f50de445b2ad464132329516c82f114f4758422880e08131171896f437d587647b14ea8760604c7cd453d33f91,0x5a3159afae40b3be6204c453bf0de4496cc34430a60548d14423622d8249fcb883fe05548760c728485f6f623ed6e5e4f0247e3f4ee5811afb13b8c7ca074308,0xcc4066f8d5315c4098984556a9639023bb3d4a4]) (by decide+kernel)
def stopd8_4:=stops 56 [0xf149105bbd38fe10525d1def4ee8bf0866657803332bd5647f0837257e7e8ff9f63f8dcc82def0dc96e37390bf1b91c5f8dc802bc6e4416e37208b708372e8ef,0x8bf0ce8bb0866a5799ae427c719a93e00cd4afd031ff4047fcff1fd624713e107a4af003d2579178ee4ba3b92e8fe10524afbc2925b8a4e42fc70a497e00524a,0x3a1857847508ef12f745f39e8fe40ae8bed071ff4147f0901d1dee763f99bba2f9d08497d0003a3bdd09a95f59d17e20ae8be743fe5f047470ef0859d1de13ee]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 585 895 [0x7a5239704c61da1d86b0452de6d3f1b59ec3c63b198565114909cf41f312b846c9c5ae1b39e524290241ca2b881786c5ca484138c467ac2715d959a62419af18,0x446af988345101d02b24c3794a082624510811260704510547514a09be3cc36af24d13252310ec1088db5c6446adec21fd1cc633490a420dc130de3256519084,0x91088c4c2231fb11e0164997e84a237eb918fd08ef886f0dd326331e91865b642cc56087e84e712b8bd82190fd0857e212457299f6189b08fc882f0d89b081bc,0x91315b96944150563534c9768d328988930382c8a64b926468a21d04083651309d6cc758a7b10150caa95234206a1875467d1967e40376d944696bd33c3f2877,0xfed5310548c06a21b398c176392310c331ac46d140e6f325c46996cd31874f7940a948d3652266b10264e2060f60b3101b048986c1394453de6213895c3d89c1,0x1b63728c857ce3b86e3b55daab8e]) (by decide+kernel)
def stopd8_5:=stops 56 [0x747f08582c4ef09f0b12fc2742c4bf0c1625d967412fcb1ce97e10564b1de59cfcbf39b2c5f84e8ac97e18564bb0858e1dc58e643f8716387f002c70ee0c70ba,0xb5018ba5018bb0818b1d618b0cb9f61b9163ec3055963ac316c87d861c58fb0c00b1d6198163ec304f97613a18bb0816257800b12be305897f282c4bfd091fce,0xd08bbbc18bb0c2825d861972ed14431761b9176182acab0de8bb0d90bb11f0c5d861c5d86005586105dd20c5d862892ec3143976e8a18bb0cc0bb0d18bb9418b,0x2c90e70818ab0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 1335 909 [0xa3bce4796cca72877a4b2cf4efb11e4643943249cc3222405580fd28d409a625511a219101704f4432215f8922d584cc086aabc86472810642d2c85a23d640fd,0x9226632c8afc43202075482720932239646e1548be889564044e7a0817e63d51df0e715b146091df0afd8648aab9d1154ec4601aa507fc32311e95eb33236527,0x10219068a203a3280a8d5225e282ab2821ea4a5e23282232311e2b8246e723c44624270c8c47a574210847bcc4b11e5bca12b258546ac478ef332c77c39cb621,0x1156a7d3bf92c30779ad897ef9599d5164b4e511eb207e88c81a0aa45ce1e8c3a0631bcf464ea98ae20c824ae51875297663d8717a27b7b086ccd68423da5297,0x8f6a8754d34636514ed0ca5cb477a7253bfb532d34311cb42cc8c65393be6423c51528d4075aada535e168d2d1477a0b0fe508b4e532c8dea60d0c2111e6ca39,0xbe8618ea2d59d4554c2236d43e186fbbbca6be295ac5ae5bac65cf0f8d4ef945d532d14f177a66b26ba6fa099f541b6895b3b69df0603e0a1b94865254efa108,0x3929afdc99459e9932665cc990f288f2c2c408133dd699203f948cf7d2ef4a82aadd4ab4b34ef8668e291ac1addbee62165582ed1958ce1ac77c1de09d7a48a3,0xe6875e4b3d3be823f2819d0585ebe392face272228b325a2c8f672cb2cbd3c7bf97fe1e530266be7acd24d288a372297b937f1ca2da2cf452f900e8ef9961965,0xcb0d8b2cd499a5f7fd68d70d2186134a6a62650962d134b6257123f2168ef94640945b648f37d10336dca1264b23cb3be7a8e80726591ee6564191677cbe8f58,0x3cb122d4a281ed9c609e9df2c8fc99f7c895c94c85acc8aa727543ed48d66d68d67ce07bf9e74435932d90c998f1c373bd8e5e353ce470ca694ee44594074822,0x1520d28d52d60d68d23373dfcc2a472b45335fb93292d2b09a7a4277d85923cf4b11ef9453289b53c70865a843e6ab2846eb40fb3aefe78d110ce8c948ff788d,0x3295ed97cac815564535779c40b77f3de8c7af647a71ce558e3786156def058b5c353c6c26935b39a1633db6e4130af1d6dd632f72cbd414229ac3e596b2212b,0x4b5b35596b7cc277cbe5033c41c86bcb32165557dc8b531d888d1aad15db988bc1f0dd693d977f3d8091ede609f10cd7df2512713456fcb13af13d3bf95ae459,0xae50c1c6a26a76ac6e5416c66a98da4db0db6de6deed3be066089e9a42887822668a043ee43424ca946fc68cc544247a3bf99786ef1bdca351e28e44550cb7dd,0xad0e954ea255ab55e]) (by decide+kernel)
def stopd8_6:=stops 56 [0x7c274417e13b48bf09d7432c7784e842c6784e842c7798d962fc274b6437c27471637c2740163bc27427cbf08b16578058b2bd14c7bd0b1fc21648738e2c90f7,0x9f27c004f95e13e20bf5013e5fde09f2fd56c7f9413e5f842c13e67842c13e779609fc86f8e2c13e6f802c13e779655b2ff43c7bd0d1fc274211e6363f84e8e2,0xc7f282d08f6505b21fca07163f94002c770838fca041cbe08a0b1cea07163dd4002c738838ee114163bcb04997e1ae58bf1071fc204f91e1027caf09fc84f8e0,0x4a0058ef55f1fc2282c77282c1267f280d72]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 896 1112 [0xb4c566468b4c501d2d7182b47781048229698886cc2b8558c37f208a215a7d11f38818ef8854f566222d12aa322c86859137a7b988a667fe6463a1942a5657e2,0xac2986da7d43264e6d314de68ab137d02152d310c2987cd12d04bd1f440c096b8546158538db4fa5b477c2bf10c0b9d0558bcc22b98023017c2928817815836c,0x114f474afc4ad94570407f6990c8e0059c6f45d0afce005ad9a6462509c320647a1feb221642fca24c7a0ff86459991b29031d97a043ff24782b61a06049be30,0xd7e22c204a3f1140739c2a85c2104c43a93f11105588456280d94422b443e2b82fe703e30875208607588f56fd451847a3a0ae2431975054ea1faa2ae5323f73,0x912535ed81d8437cc8203944204cf698437cc826244b9441964c25f88861483e8097821ba03e93d619afa86cc9a9e9f88a3d01294448303e9051a19e54887d88,0x8c4629712196582a6ecdfd081a3afb22728a6fe840daa7af54335581ea498c80311e91a18fe840e8fe840e229ea18fe841200ca20dac8a6645332b22c8c899cf,0x1fb99ce6f226d8d730d9572905a34c8ccebc2a354308f4131ea06caa1443af3290a627a8241442cc77c2de515b101ca4548f2b335a0388431b6f8461442ef2c9,0x625d111b0ed9365359350a916c8840985488ff0c1306a0568b296c4108010f857a73112d88249542b8580c96c43a8578b650262c990f28b971b2581c1b2ac06b,0x11df14c1a82b0ab1d7991393d9711ec38352a9b3a865137aaab112732f0a03acd42a46aa10cca29350a916]) (by decide+kernel)
def stopd8_7:=stops 56 [0xc7002c77961352bc2161077d62c5f857962fd50c7f0948b1de58cbcbf0b32c5f960912ed0647f085a31de38b463fc0168c77961bf2fce8c7f9410b1de22258bf,0xae962fc47c2163bcb0b7976e923f841c58ef11f1c58fd1c14258ef1c58214f7d058b7d038b1ee38b643f47161e93fc73a397e3763f8dd8e2fc6ecb17e00b643b,0x141c39d40e387ba80070e708a0e1de7024cbf0d7385f961857842d08efd111fef042c77ba58fe10b7a3bcb84b17ca8e3f842d90ef2deb21fa3d65b21deaba3fa,0x2284877281c90fe500121dc1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 1047 989 [0xf278913d98af229710911d6f4ce513d6bc16758ae3225c611ed3c10915cc0c460913de8911cc7b0d7e926090fc233f0accebd2de823bec218126bf3ac423d89f,0x8bfcb9edf0118392081bcc30891dc2117bb9c6040ae8f35611091bcc3bd3df08c3a6bcbc102ba3d3b5ce246702185790f8d9a6f49918915c9fefbd8416f2c245,0x36f0240821d6c491e61de9ef8461d628c478212438ef82123b8a444123f848dc461e4db891bc081fd48889902f048103b998ef84bc56c5182477d88fd30c2150,0x831ae1b0416e57c4ef80929c5046ee1193840829cb9880927c90492e8edc5cc4491e0493e186b050839508c5ca5edf0118f920823cd60a3be024976608d9d982,0xcd088496e40748ce243a84092fd918ae6850c024b7251df0afd0839c32de68464e6205e020c709588ef8c236080c61671159443e02b9d874105f9671180495e4,0xfbd8d7b620ef7b125b8489e24e7024df21e414cc3a91be7b6049ae7904e684499ec8c4afce6844518d761d1263b2314315f8cc646224af1cd0a1087448be4f39,0x4049be125f8f69f01ca45257e0941dbf8a6081d3090849ca60946127f862304a127b86190211f3182b9d024ef5b95f8c9288108b98c10ab5c56083dd6c4f0487,0x17747a768a0943cf809b4881893dc302246bdd71d1f01042ae60444e024cf1e9b28a44a2e28c084dd6d22507093bc2e422b100943c9f0141b5cfd71d0425e5c8,0x25237158218f0239e5b10841ba631840723598dce90cf2ed0f919b08884a4e35e106128f8a23d46e0ac10bfad825270c47ce302177479d18884a3e15919ef382,0x61058129f95a16d71d61810eb9841122b42218410129b8f404a5e10253730860435e76252f0bd09ecf50bd0891b8ac10d3811cf2d88420dd318ac432e0f82517,0x134f60ff35ab61128c9cec75e112b384abe1204aae612a7bd9449de8482e5ae91d408abcc80edc5d848d132d8609825470234702b0454eb60951c2b186623c48,0xdf0a0391895bc813105bc2360129f84a1e1253848fe10919cc22c74d6890bc23c719d8b08dfc8466e28232f3a22ef24dcde44458e0456e2cdcec46cd4e1a51de,0x656259767c4722207af1b313f36adb0c2b43a30963cace447dcc6362587095fd6c6102b1d12bb84ade48347a2b170304aee36515f098c0fe16f29]) (by decide+kernel)
def stopd8_8:=stops 56 [0x3bc404997e1ae20bf510041ee1fa20bd5158bf5020a5f04a4a0ef0b3505fd20932fd4048977483f4bd503565f045008ef041265f86b822fdd347fd151ff44c7f,0xe97e1fbe8bd1c1fa5e800fd2b4007e95fa2e3f9da8fe11407e9de1fa1265f86b87e97ea0707e9faa0007e9daa0ed4bf08a281df4024cbf502e25fba78fe11408,0x8bf5038ed4ff5038214ff503881cff0077e5786b802bd4400077a81c00ef5026a57845052e7794b84997ea0714b9faa0014b9daa1d44bf081fa5787ec82fe007,0x35a3fa81ad2fc70d697ea070d69ffa323]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 877 1203 [0x221b2903c74aa3b446d58fc41ff29910ea59163031660223b62c1980aa41a9b8a67bcaa0c64615e3a90dac4e26decaf6281f20988a0705904c0ec98b6274cb62,0x7f914c4a304652519462f03b3544e095173d2c48165121b231619600a388cab933e25521b88f4600b2e4f535e2f900fb8378a91d55364cfe42aa1194890cd51b,0x835e60d5251d03c60ff80b8874ea9c99618cf9624a3036474606606a90aa6e1d45f201f70ee27e74754a8c01f70ee518f45e2a46640ab310cec273d941fe24c1,0x61b13081310813101d0546a49895b031901a81b04c427185d5c43148f203503609918984581bc9ed844723181591c1922cb633035486e5182ac667f3ef5ab194,0x611e91a704c369f94b62714ba423d940e64a0d4aa8f6c3a323d87130b28758f66542c2744664465223147546515d01fd9956d9c9c41229ed5e964e2099af14cf,0xac1a86e698acce7ccc058c80d4530aa06c0f107fc05cce66548f20bc1736942f1fe23d91e62b3b0132301baa8928c0c9fb0546a6582a5a6b9181805971bd0a62,0x62cd496c6c8bfda7e6cb3526335e735997bd27b41cd9905edec3f7a460e5e63648f988fe04360893323205f350da00c61d05e06c8e2c8929ec130d83021bf9a8,0x26733eb88cfd3b9ed04467e07004ce1d4948c82d28ac634d63b41326c20b50099d18ce233f1d3d8026711d211e6035259a061a1b668c74d7610ee457188e3a1b,0x644b24c511da89554215c26fb680]) (by decide+kernel)
def stopd8_9:=stops 56 [0xa3fa815b2fc228f477baa8fe1af909fd1d1ff46c7f504ce5ba858d2dd40b7976a0eecbe08a071de3824c9f503824cdf0d71c4fa80d71c6fa88038ff5038284ef,0x22809333d42b097fa463dbd48faf523f840d723c206b95fa423f84501ae67845108ef841264f86bc227d409797da3e3fa81372fef06b93ea08ccbe08a201de74,0x92bcba6417e00ba4afd291fc214c95e00a64af299105ed22992f749c7f7ad1fc214c9c3bc23d59c3bce69297eaca70bf5030af0877e57ba98fe1024c8f5611fc,0x12f803877842e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 741 1268 [0x918263a2e49a6da9f9b4c555b10c118078f0eca203a1d65782f38d04fcdb54d72d8c6be5156d553f3694c15f8e8c00fbc27e1b8c0993f4a8906f62f7816212ac,0x4986c0f0a918cc648c60610078f148d14b60545b0567b18346303460c3a6bb003ef327e352a9b03713b7b4fc0cae3a8935dbd8c189b6150bc9c2e8c940951e39,0x1ef59456d863da7e6e3e24a7bd630078f1b28a3061d185310d59b26cdcc357341ab01cbe520ea41a4629711ec3e4488da8631ec42e2f1253deb1d1666506e59a,0x316009903c798364b52b0a0d23075e9cc104cb68932343b41aaf39f3740d8cf2dd7830e9ae0907a682600fb87463d170a9182e51d039443b059181856ca066d9,0xd2346fc1d7b1a31b9a2ee623d1d03895b28ae080feca2d339f30d10b57a6ebc401e3d182b68cb4f69f9b01338494f65b180f7476c6bc0f750ec108a203c7584c,0x35a6d1fcf8072a1b3ea41a841b9edab6134615949a034f526d36ff691827c02604296506e7b2db3ee0cff0cf830078f1f4891a0b37310652a6b16c16ca6a18a2,0x7a54c97ccf464f99ec4c204e2e8f72c09890ec03a64cf78b87a2188c6b907f34cf78b89cf411ac13103f9b175981c119607f6ca57d260742545a8e8d5377a831,0x303f9b102fb7b015106cf51904c649be0c194fcc4098813fb7854d71d0300ece3]) (by decide+kernel)
def stopd8_10:=stops 56 [0xfde1d727ef0eb97e3ae00af7af1fc75c417e1075ce1de3ae38e1fe3ae00e1de71ebcbfd2b1fc97e113e74e3f92f882fc97e917e4be10e1de74e70bf25f1c70ff,0x118e1de37e70bf9410e1de22270bf9438e1ff2801c3bc2243877243990fe1c90e1fc0121c3b841ce17c1121c39c724387b804870e70890e1de1075caf1d7844,0x3bc4d4e15e1281c3bc5c4e17eb1e70bf0820e1df58e17e15e70bf14f385f04a470ef3865e5f8599c2fe91c907b8489c2ec654e17c1011c3bc24638778e8c70ff,0xcc471c3fc01c9077c00070ef007321de3801c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 701 1291 [0xa3ac209704308a7a3a30cae95310203fb427060642f03825907fca20ca6de3a6b2db0073d184035e7e4d9ae098a5d3e998c1fdb22d7e981c02e7b9fef46ba0e9,0x2a31fc894f474b7a288f501ca210df591aa09884204c41b05988a07598947c11440bacfbc4f04c60dcbb7a9fcff7893a01cf7e621d97613cd31a5f30382cc47,0x2b10c92736b894c5443b7c601f767c5c244430a942484656b880087c2bd28b5c4124624c4b5c418941c8260762999fe04d0c7ee62564d8ab09c1047a498aca01,0x6f9323102097623c53fdf7a424f281c49b052e274c2406de9e0a5ed303884035e7e4d81162098825dbd331881fdb22d7e981c02e7b9fef44508c9040ff984588,0x1fcea96a0177c6403ee4b53d97b1ba403ee00ece28c7ac55a224c40fe02e28c1641ff2351a8ce2186fa0e960cb2db2625781f2535830b212e46c99ef68ed39f2,0x3fe4533dedd1a2cb303fb652be9303a07f11445101c15b194cc151a8758d85cf52b2f46e900f38de22328ee7a1633a491be07cb207fc94407cc56d9066232ae4,0xb9e23053ff7a4c1c11ba4c57a07f0509b6fccf7a42372ec511262bc40fe308d8202d959402e78cd95e3194e6303f9ae1b624c606b18]) (by decide+kernel)
def stopd8_11:=stops 56 [0x47c71c3f470509c3bc214e16e38214e1ee38214e1ffa0e16fa071c3dc71039c3fc71cc87e8e3990ff1c3d270ff13b1c70ff1cf5a70ff1ceae5f9988fe66238bf,0xde8070f715b385f84f470ef75b1fc21cc877c03990fff47321fa3d67321de53e7321ffa5a3f88f8438778b79c2ed154e17ceb23f841c70ef1c7241ff0071c3fc,0x26cedcbfd3309b2ff4c47f0813690ef3b7485f845694877e97a42fd23ae97670615e1211c3bc754e17c10e483be11c907b89b9c2fef0438779309c2f82403877,0x22c895e01644afd351fc204d95e0026caf3b71fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 888 1324 [0x61d41fef05913ca0713cf02e7807cef78074490b279fef447889e071264a26674b7cf62e67039971711ae7a3a309b79d5843bacf63a316f33ef49966c3ed20e9,0x80767cf3a39fc68d0c7da10761259ef55f8173cc9932db91846b8edb295c990e4a08550a9841fbc941ca64c56acfea212c4ad5d29e11a2a01037960f6c900b9e,0x42f9e25584ad9230b51ab954ff6befb4055b058173cc24b02e7823767094f6c88b4626d4fbd73c0b9e64e51d5cffa2126d35e5cf61ccdd72049ad96cd562ba20,0x944311830b212e4792313088d154ea05cf1cf01f792a2d72a01476d4340937e882f45ae05cf1bbf455c64ede8c59ad6f6493de8d74805cf135a41a9ffbd911b2,0xe7a0c028eb78008841ba7c6a3f7b203acc5607551a39e0143c32b573763de9fdb00b9e108374f8e3f7b0901d0260740143c82a0177c086a33154a23d46e0ad8c,0xd140e88c4985f286bcf974eb0def0dcbb47021ac8266b28ad8c855a514bda607134665b9c01f78b284f4e79ae3a59422e23d0a88c82607639e0143c32b57374f,0x32d9f6223101a3d0ab0c30079c228e88c8866cc4fd67de99b42dc469a6214b815551a9f1944afb4c4a81ccc60fed916bf4c0e19441519008bf08f478d056c645,0xe06d25b84c8c594899adea5d575402878ab4b358b5c341fb60361b62b4a517044042b928ed13b25a6e6ff2944042b8450dcf600b7ce088050f656410ae1fcb12,0x60558740c37379e91a714c605e1b15cc880e5111a1388a214c5723451394430245bcc4644502a0adcb6c99188cae72dd2646206c8206a08ce7cd79a6249c8c25,0x288a06468a0667d1442031da4c8c81a56e4]) (by decide+kernel)
def stopd8_12:=stops 56 [0x7977a7e3f841c90ef1c14290ef1da7a5f9d48fe75238bf1c0121de904d4af089041df59217e129243bc2cd217e90244bb088ce57804672bf4ec7fd391ff4dc7f,0x8b7231805b918c02fc8c4717e46200afd471fc219c95e673e8bd1c6725e803392bf5147fd431fd20c2bc22484778449e8ef1bd485f2a58ffa823fa42672dd20b,0xa50008d33c6345f9410234cf12d08d2fc444234bf9438234df18d1fc0046c633c2046c633c234384bf085d657975c22dc717597e00bacafd491fc211895e4630,0x6347e08d18d2f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 638 1374 [0x7dcd41324bdb307f8ee3d20e89882fc42048813933e353dc16bd66dcd30cd103104bccf91e3b44c457e21024594899ac93235988131661503a1bbcc47a3a0ae2,0x8365b1380d531a1194b9c13159ec06a936836c5b66f9eebf2da4a479158c6b9e8eb1ac8898f63a8d644e7326d2b581b6095ba61b12261b28b36ea9882a46512,0xdfe5b0ad444a73a4158e9fe19f2b20ddbda4a30e8c298acc0115b0c8c3a6b9a61b032d8548c06a232c218a44722b186623c598815c6913359a65b00a88027f81,0x5f69440989f86d47c131662b04e462610a63465108a7ab3114b6c0840153aa5ab350158eccaadaed2d8510127ff3a28e86e9016f910140ac75d56d4a3b9069ec,0x75992267a071ad9ec2311475148c02a3ab2898815a2303e40d58d6c4e346511ce1b1148c10a62b102728c0bc8c15c03c786a559366e84e5b04c63d0de62c826,0x2d0c51550ba58ac2ede5a304c8d66054de532d7a0ead99231ae469fe03504cf6332c0c993102230d651027535a646cc73c74a206b991af723095a0659]) (by decide+kernel)
def stopd8_13:=stops 56 [0xfc7046c837c234214bf13b08d2f82344d4af42108d2fb5447f0811a20efd4f1fc234cbc9f0b308d27c234244bbd4d1fc20208d3bf52c7f9411a20fe9408234fe,0x477888822f65000477bb08ff2898cbf951841fc11a30af1d508d2f82046c833c4dc234bf4391ff55c7f0900234cf13908d2f8b84234bed551fc2345bcbbd531,0x883be5041077ca0020ef28f1fe514797e51e20bfd59105fbd88ff29ec4bf9558bf942ba5fca1eda477ca0948ef3231fe519197f282ccbf941225dca1ab2fa504,0x88d02f5d8c7f942e24fca1712fe50f6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 681 1398 [0x78f0eaccb6b310c0723598b310e881313198cd31984df0009784a30394b68531026204649310b31148c48996f31088eb3166264c421118856261644912a6643a,0x11ed5325f20981d8437cc82665208a21666b4153add4441a45a3a81310b2b9d7069df9b35ed856318afb4a64790a95008958c07b623dc6e9a64b8845b9190680,0xc489fd6c21be223f63d1d04c4a8fc6fce784041eca49f06d79f7281310204c84f8c2679afde7977713854a2031a8eaf7891a5c4f99ec5ac7438c847394649442,0x1be2999482e795f04a96f1d10ec531aa9d7cf4c8602ab008bc191d2892a6bf25125235a9ea6ca8fd3e811de7735f54c604c613e9033a66b6408ef6511f96f1dc,0x1c012f84c0bbf679d8f6910953038025f205dfb284a5db313ac4210025f25840097c0742711460aa51ac4e31ae17ec84e204c6ca51ac437d652192228810742,0x621be65213385bc7731b5803c7204cd675109d25fd7f5cbd19f0992fc3752fcf442a213a542fc3733d1491fa323d8a62661a85f824c8846ca417e6b80bbf0843,0x19139971dd790f9115f3d1d9713e36b619edf9109f06d]) (by decide+kernel)
def stopd8_14:=stops 56 [0x11129b2fc4b4444bf945225fca09e8cf12df45fbda8ff285acbf1c5365f8968e2fe50e846fbd98fe39eccbf95a0bf0053657896802bc444015fab637ca0940ef,0xbf9412119e5263f949c22fe50f797faba3fca15b2fc7b515caf12d4572fe52b597e10444af111845fc01112fc444c94af1117652fca447f2911112fc7b4444af,0x9e08b695e10994af804ca5f932802bc99758cafd611fd5347f2658c5f9e093295e782f6e57ca18578429b2bf57c7f1ed29b2bc209695eada3f8f689695f295b4,0x5b4416e2da08b716d8c5f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 1082 1428 [0xbcca446c226b81cf4d844121d61d3ef1127b33f0c133a0cb5e51662101e12e213e3018c235ece8c2ba289ff619a629c20a1d6fce7e60d45312a81aa51dc94b7a,0x62513f07461215e69884203a4611828a1d043519d3612bf30516b651a303a5228e82329427d662015ee1d3d402bdc518421144511443a90bfca218135149e8ec,0x2f2107eef39fa8f3c740f1a9e808bc651870b663a07ce03503826a2930e10106e13e60c2ea19c0e961d498e74c08370327e5e69839482fc134114cca44228c67,0x509f221663650728ae0e81e07378e8048701c2a9dda173ba2d7e981da5d31ec4fb301e0e8c35184fa75b6508427d36f1d9799043b24c47a6b1aba97ec2c8c802,0xdc8d3a1d494ad94678847b13f9893d89f6783a3389f4eb453ea0154a8eb01b234592ae22be07fb0df988b7e41313091927057cc0f91d35cf4028e1b23b578ea,0x9d54c97115f288f60988412e91af674603a768740f038d4ff8ec13190d621d2dec03512012f835992880e2004be48c8caa66b299ea9447a3a063504460b24de2,0x309c11d4f6090097c302512e80d9264650991f808151aba07e50045e29e9900c2e20d2dd1779d08673da59d24c0e0185d924c40ea00c2e422be51084211ed398,0x64621d012ce1143713888cf41381c4c214c765c3fe270f9880487820dcba270dd0243ce5ae88f48c3974ce822748a30748235c40625710ded08a3b6f1387ff5b,0x4511e9440181c06f047a3a315f3d000e38aa754aa065b9dc5553d9268022f3a7da9da90fc64ea78d6258524196e9fea771770dcf4f65d02ee4494cfac8b2c90a,0x8a6204cf46146129916b00eea280aff14c880f1d030a9bd1a65b049cf45988610e88f6089315c47a3a698ae3a7a09c635c2fdb231ae7a3ac098e9262123d8262,0x32305f9eb64741b2e]) (by decide+kernel)
def stopd8_15:=stops 56 [0xc6c62f804608933c24608933c74608937c384224bf1bf0892fc211595e45638bf22b0057915882df59c7f3c122b2bc20b695e2db00bf16d1c5f8b6802bf5947f,0x97eaa23f84a41127785984493e1661125f84884497632a1125f2a78fe1010449de40e1125fbb38fe3a30449bd1840449fc0a30449fc1c318224fe19b8c1127f0,0x637e5fc676b2fe36b5976ae61c25f8c0892bc24008933c56c224bf293805fc01c1126f84284497ef6a38bfd691bc2500893bc5c4224bf7691fc2080893beb044,0xdffa2f470df97a006fcaf7b91ff5b47f8cf725f8708df97e33]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 799 1459 [0x30e8d91080bf33e11394635c2fc15dd402cdc351aa00dde596420dc4e553a8ba55dcc422304cf403778c8a63a0d98c473d8e8710880f94ab6303a0c2729ec4c2,0x8e944466992dab2498815888d0049716f61454b6514e10e49890262afe62123d826012ae465ddfc2a270dc328ad93108f48c69724c41ce0e8842184923edb006,0x96f2315f3d1d47f0284698918b781dd4d2044e0153d04c409bf9901ab23a3030263a85322350a6456a130056314c1aa02c8d0264769bc9ce7a1557151a5363e7,0xe0f5a0b253a6135c2fd1d3081d723a511d4b79062319210275c25447a239f91081be610227cc9cf1d04c484df109f04b22017a34c0f94c9acf6879e86fd1ac59,0xc5b11464a606fdd3b2104c43b9288b7823d0a8818e78ee63206137c1200eb2219e0367c0651d3d40367c964a2105410c801e39bea4da6d822701a85f9928909b,0x78cba01fa18a2291dbc072782ad44d0aba5105f0209891455fcc4247b05914c7508a6b40e8a6326824826240e8a5c1002af16f602ad35943dc43e630c66c23a0,0x6a842b9a621007598803944502a898354099ad01e0125c64358ec4cfc880f94854492b15488b50c9d29ce96037cf26d2ad013ee0e37da1dc1907fb43bb3a2072,0x111a42991a781cf508604cf607a138c7a3ac08d30]) (by decide+kernel)
def stopd8_16:=stops 56 [0x2070c63bc0070c63be32b897e1066caf19b845b8cdc02dc66f217e33638bf19b0057eb78fe33740b7a43365b8419b8c778cd808c77841bf2bc6fe417f786fcbf,0x2ed1fcbb6317e5da20bf2ed8c20ff8c1225deb88fe101463bc0028c77bb68fe10384af0e1845b870fa2fc387217e23e1c25f8e0e12fc007095f48384b75711fc,0x19e2d718bf1bd8c5f08f848c67c62672fe30b79777874637f4462fe308497d184d4af1718c4fac7c627d08e317daea3f848c20ef011841de15f1841ffae620bf,0x17824633c5f6317f18764be091bd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 723 1486 [0x8a465109f9ec8a4090728836510b9463d9104e071876c2cc4098ed21853120d3c8d020304c4853234f1005771262742988157c42b89090307115f2884511eca2,0x95c407f629888ca626820117e4f4090233e81310ae7505ad1544a111a5ed0882af7a0117e183f33ec8a1084e50dc64aca32108f4a472e0988f44535a11ec88c,0xf8024bb26581323c76819641101d28640125c0d904462419f5f8ea0d0805e964092e485303c64df18fb04f620092e18407863b2de0c189c03619e9cc671d41b,0x97b04c5903898429886a95320497140c3f3add2d94c64f01d388c024b8055784e1b9e9186848a46b2518024b80f319f945038652510219004970021f22646801,0xfca064f14c48075e4d94084c801d7b22067e64bb3a28e82f403af311f88d699e847b481c9303a188f484b096b1081335a04c4503a043a89892700a85bd0a6210,0x20997544c5c050266b598e82663682620042e24cce65d413114f56665441b5988f40e81303a04c0e81303a592de4bd200a3848c156b791fa2710d44a94c2aa55,0x4c9320ff2b9cced36076c457c931091ec131140eb273dd4740f0a855f402bb91904cc9262ce64d4f505732ea46b]) (by decide+kernel)
def stopd8_17:=stops 56 [0x7822fc20ff95e3ff90bf1c3fe5f801ff2bf5e47f08087fcef0831257bdd8fe31238bf189005784189047782d772fdeec117f18615e1234233c4be317c26f18bf,0x84d4af094811da22a3e842632bc98f213e3898c9f004c65784044c677a348e27d1a42023bc210395e0081caf080841db581083f42bc1083f40021076d6045f85,0x47604bb091d7f2ec245434bb09156f2ec245dccbb0832a57ebe8fe106acaf1ab905fc01ab2fddc47f0430af080a11deede3fde0808efd7b1fcbcc116fa0116e0,0x12320bbbc1225dc00912ec2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 719 1486 [0x51b92625e86f281867e3a90dac4e26decaf6281c131140e085e2e178785dbe2ad0b71cfa8422eb764740f45b819474f401d396623d45115f04c42bb240c47c3a,0x5ec109c1701afe41c1319331457188d00d7f302f1d614c0e8d318a35bd2271723159e81b0205e4ecf82e8f4603d7944e2991a5988360bc7c53db0804cf8360c2,0xe0912289d0b8923e2e7b43a27108a229ec12289c47b48843a261037bd308127179781afe17406037fc1bcd71806bf80c8c06ff8378de88a213c100d7f09f895c,0xdc34c6992e0bd1c18a6228a5c5e7e179b98545ab9c0311e91a04c4511ea04c42289c531874533dfb1084e2610067bcf48d0194407a00da5d250dec063a9c1382,0x996608217ab8a20388f525027743a3002bf30c9e75742f2f0bc9c07ed226217a7817a780c75848a204c0c4c224c4084e330e885c63d8840c0c83f48f00417a39,0x6905b08ee6cf403b3b5e93b8862890263b97a13cdd8183e53da76c28b88ee0bd5dae3a76c2060165dea060f90ee224c4f0476c234b80bd9c52c91038a60bd7c2,0xe10c214cd6863eb11bf29ac10266b42fa71ac17cf85e2f970be3c7d6237e8e044617c3901069400ff98617bf8fac4be86fd95e82200ff8d685eee18a30bdbc8d,0x778bedc2f447c6063eb177a1bf623e1ae3c6fcfac45f5]) (by decide+kernel)
def stopd8_18:=stops 56 [0x5997e166eea5fec185997f08cbc9f0b3844fd21ef2f42529077859c82fceac7fa417a5fde0948efbc1664fde0b32fe90be97af7a3fd21392fc204895612308bb,0xf9564417fb1220bf0829e578e14f2fc00a795fb0e3f8414f1077d614f2feb11697e15e45a5f8a791697caaa20bfd85105f8c58df48615a102ccaf0b32e32bf40,0x4082dc7bc417a10414af105905fc01052fc417217e38414bf0020a57aba8fe1763d841051077aba882fdde4417e17620bbac20a5f85788297f58cccbf1053332,0x5615d27c2bc5749f0af15d2ff]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 892 1518 [0x210df05f8e447c1877310befc3a01c3cc21144503a0333e176094d63b5981cea5137e0bedc2faf084bdbb5a03c7c12026a8a662b00bb82fa702cbc2f872ce62,0x8bf9c2fff268f8e8bfdc8f4c61fe47c34819d335a17f7902fe70eb08769091748a1b588aa065038621842ff402fc70bf7c3a510bebc5b05f7e05fae411f42fcf,0x8c05c098909be2038223f437c603ccfa048262cc45111d020efc0601e1d2885f6e2d8c01c249791b279a62900bffc262818bfbc15f8ee63080d411937c108604,0x629dc0c5e18278608e181f8606e181790c09c3085f8e185fe301f2e69e918688a5a294df8bf3c3a2ff180f96b4602e33e1a42970a5021be01470bfd57e0988e7,0x9893a09144e56d7cc2fd8601e17ef84256dd0d08e133c52b15787c91186fc183380b5e1dc60be430570301f0c01c2fd73002bf024b1ba5a911e2680a582af8fa,0xa7a233875e5138261b64b265b05699335f98818478930610e49181bcf44e0c21c4bc614c2a10b3120e93a5113b33eba48c60fe6451380c1dc9ec2706183784e2,0xc77aa2805f780617e109030b70c01f0075e488185790d2f4adb030a77b89d9b5d230770c27cc93889c1860de138a6251824513a6635f30bf6184b9094ac61dc,0x930615ecc48075e52f1397ec0cfc488097c5100c33c91d4712230ff212c30f70c3bc30e70c31c30a730039f11e30df084030d70c7aa22186794bdbe2004be483,0x5c623100bef0c0bc741893bfb1cc40711ea18ab902018a7818a38627e48626e0625e189390c47c47831170c43c950fa0c41c29830ff14186f8617e488de09c8c,0xc55c09e706f1bd064a45b28805f78697018b78a50e2074210948a18b3b5a65e08a51221c623c490626e100bef1ce25717b04939c05f7818af81319331418979,0x801538109c0631e18c3985ec4e511418bf92084e31ae7aded3e631efa0c32062ee05f784a1281013ce0de6b8e80bef018ee]) (by decide+kernel)
def stopd8_19:=stops 56 [0xe108f0af844f8578e27c2bddec41de15e10419e15e1041de15e0041de15f4041fa40220bf0af201107f857d62fc20ae95e2bb20bf002ba57e815d2dc7bc574bd,0xb17f5a417e2d758bfad909fac389fac00afacefa5f92dd62fc256106784ac20efac0041df5a8083f496c417e4b75841ff591ac9fac8d65f979882dc5f4417a15,0x820ef090041df7a0083dc4e4417e75620bf29f105b978882fc214416e27620bf002241df000083bc4d4415e128083b4454417a12b11e12b15f5a113f7ab13f7a,0x41120ef842241ee17a20bf7bd105fde0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 728 1586 [0x6a098931a7629ed3308e604329616565146198eaecbcd685a2403af0797960d592c9ec22beb22067e52523c96e0137c2ff3d234c989be0c194e6204c47a2063d,0xe3fcf501107365d14c665608e0b5636cefd3e63ad98e895b28aed988df965aa97d7c1312634fec32354b54db804df354efcde91a469c6cc46fcb15430354bcdd,0x2d68d4e083fc81b94979543aa20bf14c4a7453d882fc11914c45a19ca36bd78e5e804beccd699a07c826251a46009be5d5c8bd89c48a2af87d4123d17b4e8417,0xdf2c94421beb21868262c833d00764df042181258917e098840137c08026f8f731082fc40137c203c1192880e0b2c5180e084a659894646a992b2f1dfa86e6f5,0x8add4b99eb443ca956a539b8b99da1854c8654ab59255aa3194518026f9aaf50ec14a458216e841fbe064e752a8c3be48713104f48c4a458214a288015381004,0xed1faf1b1768e66b4cd03a139509610ff03b2b9a664106f667a46281b32ba66fb12138262415cc807034a262bcf6020721026223e084323d86e17ec519803f59,0x12620bf11d52b2498c6d5d63597789452d039a62041d06245ddc4e6403eee71dc60deaa91d00f39813325131024bc6a8742ab40fd31e8439991202ff31649705,0xca25fb50bf0dcf5c48d27a3d714940c2a903]) (by decide+kernel)
def stopd8_20:=stops 56 [0xe009a95e26b908f1c26a478e1352bc7446fbc1281de105c4af1713b32bef0b897e2e2efe5fec78b897e1108cafd8d1fc221095fb163f881856881857848420ef,0xd92be0001d93bc4e4015e2730001de53e00af2f30057803372bc017895e00214af1c00214efd000afd03801de00424af1c00424ef13b005789d8e007789ac22b,0xa4bf1cf025fa228e2fc00f795e004bcaf003aa57808520cf1370057ec98de00814af0017a578be802bf6446f004c257802332bef400067c00108cf002b657801,0xa12692bc9a4214bf13b2692f84ec9]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 787 1625 [0x9ce27e8a742c80b962110f1269a69b6a36a46ac689fb6734082f8772cb572c3d80afcc8131dd83f4f38c5d4dc36d744aeadb1da3bfb2992898de3ba166228e88,0x86137c1200eb310df9733e90902414bd27fbc0407877107e060203c3b9ae31fa08191fa8101e43b885303a43bb2b3d1877180f5e51144d57acd6aa4209322690,0x1818bc304dac04d899e25a4e458b10c1f1e6770f33c350ee41020105e10c69089c8b18219e91a2887730d1113a1638430a99f4c21be810060c3a08473f25130,0x1b0f620670318423d1d12b64f944af41aa3da006ae0d8214c40845106d02e51073ab40dfba9b3328751d4082c8dfacc5913f66cc41cf0d8e8024f0dfa10ee8aa,0xd8b0c98601bde23e20055e437ec203c3182a00bdc00abc278209437b60363a505e2e20317f880c131090bfd086400ffc2186f8c04c1c00ffc078a62007fecc64,0x8acc8188a21d450310267b49900d8f0861be1b025fecc40846c106c643a867a3da6450d81ebc4200c13a5101e8a204c40c06503d0bc301bde51f2a80abd6f489,0x3e28ad4266bc5302a3a08430c3080d3a2b8203fd8ea17640dfba0ad931581514628c06c339ecd81ebf2c10f2895e2008ae1d1d4af2a28ad0eb7e5159266bc489,0xc015dcb56a802d7224c49be8b13892d09d204c63318b25115f821b2838262cc421900e570861be1b026]) (by decide+kernel)
def stopd8_21:=stops 56 [0x91092ff65c70849def0a38bf3b91c5f8413b2bc4ee117e8be3f8413b1c7789deca8e3bc722f97eaf638bf13b0a12bc4ec70509de2762ba5fe813b2fc4ec424bf,0x2f2fc974716e4ba38bf0821257884c82fe008497e7723f841c2127788f8e1093f4284424af1c1422127784288497e40e2125f884e42fc7084e43f47a4424be1e,0x509dfa0214bf1db365f8e3292fc28481cafd040e5be82072fc70ad97a39e1cbfd991c5f8e085c87ee81d90fd085c85fe8c85f8508f495fa07a4bf1c45e5b8e2,0x1a2417fa2016fa2017e1340e3bf43df8e3bc47f40e3f7405095fa07]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 985 1647 [0x22f22883f18f72acf79f420045e4a29b5005ae5903c3684e0ca9994b01e67c1011c71ce2ff0388012386ca58180f9411c7239e00ffc86b69662180da0f4ad82,0x3201f24b91b00e371463a8022f00357095e84684004bc09403ff000f9c1b0378469c0aa038909245c601f5e19c744206a15fad57ec2ce20048e06231bd81d258,0xe041b9453208379841a9002d70204a37b20d92623208647e035f88648e9ae0c473de50026708a07c89236623dcfa7586a06008bcc2573e51215b064e21be9146,0xd83600d5d9b7431cfc9ee6204035709598c3003ff020232e3224015780f9c64a81197203880133920937f32ea848457ca2ba007fe1b3114f62426f824827822b,0x818801ff81856c32531812304c457c53320b23a3031d4016b8a201c5e1246b2855fcc4906ef8d315f9f901ff8dc6d740ddf15097b406d96aa88b55e41606ef95,0x13101e4afc6acfda87b564634a32083233cafc42ae224532303f2204c407436520483945e821925407fe12c98055b8379ae2007fe03c0caa02adc1bc5e89130d,0x255c537c1927c6903a0042e11e90b1189eac0a5228ac895f430324f8d002af0021f08a07111f484e31e909ed0bfc6453d9440151a9d52a67d002170261b68154,0xad8a621026462c88b60a0b93c0f35221de740505c300247002af1ef3a99f4272f3109ca64a203038ab8b3e293d473f283a26251a633f49007ce0da0e2604248d,0xf437cc8b31228e89220181e1083704cf62e0792d7f9ba4163133e555705f410181e2dc4330c805ee6c8c8d9555c119224afc01578d740967042ffafc1914e736,0x1221d10ce085ff5f8321bf9cc421be0998da5100e97092a009fc80c446b557c46488d74021720055e4009fc06]) (by decide+kernel)
def stopd8_22:=stops 56 [0x4214af1c14210a77ab38e0853bc717297e38b94214ff1c75a5f8e3ad0853fc284574af08515d2dc214574bf1c3de5e8e57d2fc76ce97e13415fa1efcafd108b7,0x8bf1c40a5f8e0bd2fdf047f1cf825f8e2612fc711997f7a00e37c70ec97e27238bf1cf1f470e797a38615a38615e10214af085845b841c10a7788f8e0853f428,0xbfda51fc20b79562df08bb802de5d8b7bc69762def165d8b7ed19762dfb425d844552bde247f0877657c03bb2ff67c7f1c25e5f8e1d52fc742906fbe18fef863,0x1099caf08b1a57ed38fe23e12019f0099c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 946 1182 [0xd17c911e8218699e0698e44c4a347386c13111e6200a39914759018d2fc8611c188349f0d25cbfd0840989c0fd36e21119e8a6fd93821074617f9e8df6cc47a2,0xec3a339b33f4c94763da013390c2b60cfbc98c3f78d37c1d355027b198d80f9c24633e2dc026f85fe34cf19f415f4091a6f81a63868de1a6b9126326f832a60,0x8a07e5004fe069de369288017b814eb810085cae2ff069ce3691a7f8434f70d3bc92791a8a0e949de7446a23154887ef670eaa81f6869ce61246212601f39867,0xbc9afb11896bd85077e095c664e1a8b8055e37126b8a79c250717b08ae31ed914753ae8bd855d06fec013f86a1e1a7b8a67fde7549df88666e1a838017b814ef,0xdc6a2e01578138607e24d7f7a429ff072e1ba7d71900abcc00fdc64421bc373d230c06a4e034098350723bf400bdc5053eecc45a2206f17f834ff4694351f0a7,0x8618771a838633e1a4f8691e1d0565e150784f5e1287a62119fb8672e1877288fb841bd94772886a2e1a4b8150384f4e494f634070ce7c53ee14018cb2210efc,0xaa3b31087557e511cf2ed141d13124fa0619d9d67803e706c41ae307136d4ca230a87c25175b64ec4c2353f0d4dc4686a5e22611d1a8f8695e42a17248d03c46,0xe9b33f128e8f62662c338e8adac020d09c98ddcc850240996d9d897459bf1fcc85d291944825d11142acc48eb7d8a46539dd56dd32310cc539ecad8875532301,0x9e04c4204c4460a31308639e5a820d49cc98927d1ce1b04c4479885c741318101c13035472411e8c2e30ee621027e3a22da29cf755b94c8c424ce03e7311f874,0xc9044a3a37e0c355f1266b642232801ff30c51d2fa1bf64eb88803fe35accb68d6902a2f0ee6c0c6aaed7a4ee206aae2313086a9e61dc1310e9267b6d0ee206a,0x614c8c606ade7446a023b888cf474c7850eeac47a461cb944356f086a9e111a06adecc408a3a08a2291a746362151b90949cee35670d57cd6f310266b435671a,0xd5bcc9dd985dde]) (by decide+kernel)
def stopd8_23:=stops 56 [0xb84af7951fc4bf217e3b390bf0853e57bc9e42fc7aca7caf085e657bc8e42fc7acbccaf0866e57ed48fe3d666e57842f12bd1847f461c85fbc7e42fc7acbc4af,0x8568f7fa2f427a906785efa2fc240f467fa15b2f44e7d17e1164caf593845b8416b2bc5ae116e2d720bf16b805b8b5c02fc20de95e37b20bf8037a5fbcb8fe10,0x797e1056cafbc2b65fc0dad2ee03cc97e10764afdab1fc2401d93bef401d93dc56c764bf0827257a248fe104e601de27308bf808925f89c8ad97eafe2725ffa1,0x1008ccbf0902119f7a04235e009]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 772 1710 [0x6054614c4118847bf2468a2b47a2cc40802a30a6208c45159910a6467a8365181813233da02a062b13ac9ac8db302a3662cc8c4510210350043e44c8d162b3da,0x75f21dc46553101337030ad864a720247974cc82c8e9ae8f461dd58c15031dc5068ebca233992e468a3b04c40395c30a6208c45100d8f0c2988231140cf48d6,0x20122e63212673b9b43ae910a6dc42233d0122e04c63dca4d31012670081c0c88f82c944a3e514bd0158c2a96e8646d0ebaa2201d7c3b80577118133701a57d4,0x296ca3a06c5b397128d5231d182a0695009be7aa060303ac9460d81a321188610ee9908d7007ee0176e1dd1a64bb1e91865137ec0d4bf6026fb9b440d4d72a8c,0xc42cc0e80ccf88015b8d63b03467303e4a2108e2112917456c57b172c61c108af90093d1577c9665d4098209e2b2cce7b680d2d5eac1ae0413c0153bf7720999,0x3101c26070401e3c3536de8edd519cfa13ae8d3756c0f5e2740c1d5c623038bdbb1d04c60aaf413116f8d64d3193a086c81ca23d8559300addc20eb450347b04,0x6f89313a115f288640608f609881335a14c6ae62402b70229ef4814be03f4641b1e6e72b0180a5f1ae201b1e1d23014be138bd1027cc97122621d05ef8d66651,0xcb03228902cc4088c35884b51d0aacc5914c5a8a624e82c946045d110c02]) (by decide+kernel)
def stopd8_24:=stops 56 [0x8417d2bc5f76ccaf2ef17d2bc213095fb623f97793095e108ccafdaf1fcbbc8ccaf8030af11d1de008e96f78bbe019e23a2fde11d27ef04806788e8ff005f4bf,0x3a626e57ac2c82fc74d194af0840a57eda8fe3a640a5789b90297e102f4af0bd845fa318fe8c720bf1d30bd2bc4dc2f4bf4650bd2fef2c095f78615e5deb0657,0x1de3aa5d25f0c9057897c2907b88ec22dc476113e1214833c7be417e25f20bf11d845f841372bc4de117e26e87e5789b9de97fb6e26e5f9dec82fc4dde8641fe,0x2097c23bc4bcefcbe083aa57edc8fe107561]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 979 1354 [0x80e18da1c320eeb00d9dc06b6f106cfe420fdd1b37b31148e5c06cee628042f261aa381d195381786af421863246b5b386ea0217908f6903826218a22be23d82,0xcabc365f0ee2e57199ed48d95c364701a3641066065038ba042f0dafcc36b70dabd18da9c364f11b3c30217921c6d3e1b4380d8667e12120c42021786d2e1b47,0x544f48d3e62578e8db5c7b9836d70e804573086d9e5ce64d9e808bf6bc4e34609ca3b3d2343b94cb630d9bc21b639b9ca21d34cb637a46698ae274cb6367f0e8,0xdae29d30830d9fcb921770dc6dbe3db0cadc2fd70ba06d9e1b6385e2e6057ceee3019edd28c24a1b4510db9c30e803f73141b6f85f7e1d03106e2ff37a14c667,0xe2f6ef3159461384bab836f7030801db93c3e63a0c1ff13c72f0188734c74b72e23da8fa185ae04106dfe48707516d4ba0076e01b7b85306dde0383aaf1b7386,0xfc4e1c39dd2d827e981c6e1e4206bfe1b8b90cafc2fef069d629e81b06e273607af804631b8790a622880c13158718941b8380e2740c806bee1da54c4c31e880,0x81c41140c74600afe032d88de372f01d3e6460c37271ecb80dbbc2403b701c10874600e3abe0608a2973fe3727021b8f9d694cb637a47992e2cc74a40031cb87,0xc5c423d91f042180c3fe3a8326c3571b9f8cffb4738dcfc2640949f306e6e5703b213a10845bc36b582570f60988d88b65186e5e3d9701b7f84a3e070da49d07,0xb86e9e74d3199c2be33d211eca0087c3757214c48158238411a5c06e0e2872881c31ba7b319303a301c10dd1c314475023a306e0b31866f3d234e5114759e841,0x8494360ddbc31bc0837477b43bb0dc7c37172ea07da1dd9d62837672410986ece231d40602e0701baf99b325f9dd1729df9b8dd5d2f88d00a380ca4c46e1e1b3,0x82621bbf990c2181bc3b3ec910c228e9e884e2cebe001102728ec1791a1d8874d311e881310ddfc375f23791477ec32c70c01c321d15efb2255a80468b161bbb,0x1443b98366766311]) (by decide+kernel)
def stopd8_25:=stops 17 [0x1468c2bc614e95e8b630af184b257abc8c2bc614595e64230af185ce57c21857841ef2bc7bdf1cbddc1845dedfc22fb6f6117cf8a2ba5e8412f2bf6ec7f]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 249 908 [0x861d1dc633e1bc786f0e4298840c9ca21bcb85310a6214c4086f2e97a06eae61b338452a20de3ce10890fc4fce2951c98b8887044363a52822717a204e698ae2,0x8371d1be786f8e5732c11bd8cb5c37bf0dedc0aa7d9f12af8f637af21bb7921b0390c09c07e2d5f739e8debc61626c6ba37a70de7cae638237b1baf8659e16a3,0x1c039081b0b8607e181b9030aabc280f240c700e10e86eae66a237ff0dfddec65be39c6fde1bf3844046fbe3d8df5c840d83c302f325630aa9d9f12b380f1beb,0x716388ee0aadc281724707e1c1b8705e4377724361f20609e1823803f16b3b9c7984705e5858a063ee74375731d11c138703ef67b2d711977865ce1c0b81c078,0x3d8cbfc32f]) (by decide+kernel)
def stop_d_8:=((((stopd8_0++(stopd8_1++stopd8_2))++(stopd8_3++(stopd8_4++stopd8_5)))++((stopd8_6++(stopd8_7++stopd8_8))++((stopd8_9++stopd8_10)++(stopd8_11++stopd8_12))))++(((stopd8_13++(stopd8_14++stopd8_15))++(stopd8_16++(stopd8_17++stopd8_18)))++((stopd8_19++(stopd8_20++stopd8_21))++((stopd8_22++stopd8_23)++(stopd8_24++stopd8_25)))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA stopl8_3 (LA stopl8_4 stopl8_5))) (LA (LA stopl8_6 (LA stopl8_7 stopl8_8)) (LA (LA stopl8_9 stopl8_10) (LA stopl8_11 stopl8_12)))) (LA (LA (LA stopl8_13 (LA stopl8_14 stopl8_15)) (LA stopl8_16 (LA stopl8_17 stopl8_18))) (LA (LA stopl8_19 (LA stopl8_20 stopl8_21)) (LA (LA stopl8_22 stopl8_23) (LA stopl8_24 stopl8_25)))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:1417=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 749 749 1417 0x7ffffffff 0x800000000 (ofL [0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x80000000100000,0x40000000,0x10000000020,0x4000000008000,0x2000000,0x800000001,0x200000000400,0x100000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=1417) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 56 [0x78417e08f17e7a317f28f17e79217ea0f17e1d278bd0b71fcf05b97fb863f8878fe21e78bf2691fc3347f3c19a5f9168fe1863f8619e2fc25c7f3ce8bd3ce8bf,0xc22fc3a6417f783a4bf801d25f9d78fe52a3fa948fef463f87484497e1d211a5f8749c2fc3a4b17e10f15e7a117e7a417f78f17f00f17e7b217e38f17e00f15e,0x7fc22fc3fe417f783fcbf801fe5fc60ff2fe507f97e903fcbf501fe5fba0ff2f46647f7a51fd61c7f1a91fc3c47b081d257874]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1687 752 [0xca02394fd0ec8e44e25a62d0843b04cf4a407216228c1680cf4a2c7232067f794cb23a199a3c49dc7dca060e37ac81dc7138c53d9ee44471b246c212263b2b01,0x5bc48307dc8c659f25b15108070f5033ac8e9508910891cf4761e4a20b0f445b14e094a8c72c58c0bdac8bb6474a78433044c07dcac99742d0512dbd297157e4,0xa1ae24fe581ab1858974721a82ee53f9b0c53b751315b4ffa58a392fd09342c8f230a62f6b3cec27caf442b9caa6695d896fdf7264d71b3126cf3abb15c881e4,0x8659e2525f1238c24ced3b9f51684f5ed982cf29ed9679d0baa69ad1a5962f1beaca7c7e71a2fb2855c6f65923b5f5870059866e7571d27f292103c8df89628f,0x758acfa9067303823dbb2332d9e7614ccb1669181e53477ee413188348d3263b2cb04c6da91ac8ef2818394cbbf4b0b498b1b25a5a96ad2186d3d1d210caa685,0x22c6d2f412389c530eb56b47edaad28582b86461d92f89e89f33269886c865aa5a8a2a2d15c0c44ee27ad9446c9332cf3e63b282f2303d06830b223d88cfaed1,0x2732c2f238c7a5f2391217fd4188e7a33e4761e6eb8bdaec06d66ab8ec45183efd0596c89518c8326ae549544c6d8e5e821c6a7683ad5ae5af9b25b51b7da4aa,0x3d9620b12621087651b303a13b05ac4862155b79a0cd49adee51658622bf140717b4e88d85e322df3a644d178ec46da691c62fc11b233ab88cbb1874a244f7db,0x3fc40733d09690ed43d8e28cb3fb164a65de4a3653b69ad92d3fd0395f89e9838e4ea223e4a587251d3d52d23452a3940d5665f22095d0e43d88248637510867,0x9bfda544260a2418a777c9d4a302f1d1c912d71610e4886435b727b3e8e4de4eadbc6230b367b132de7b205adb26223e346a7c751a4f6218dbb1a076b206dc7e,0x5967a63a32e519c17919afcebcfa354afd49359302338a894776499aa9a62a2bdac5bed442418a6ad776ed70d8cd8ed096d768b6936c34c544571b89b9dbb1be,0xac882ca0e20d6f51c634c60764f222ca13a1f22ac289dc588e21d9ee4591d208123a2898a23d1d86acf47476098860440f45bc9e98d09a622cb3d07f04c0e46c,0x5186ab518cd8461064760798c1f2c47676dd58c936b018e4fe5e620792af1239e8edd5932b3aeca281764a42227fc883aacb07af130a23943735daa146efd68e,0xe88cdd9875ea641911baf54663649b1966cfc2642345aee318408bf9a6364a3bca8866ac6063a2447e3190103e5f221d23e01d80f18f12899d946cc662023a0c,0xa398b093fe40f2d550c776e9a647ed542d1cb164748c048e8d33587a3b0f2b265d0b5f84b2f7911474c5a10876099e9488e4b2c2d2ea2c5eae282cb0f6e618e1,0x769ff7251da2636548cd5440f42a6bbfad2c179460ba919b5881fdda3b52d6ca060e53e35dfa64b2d9a861ddc4af4444ff90cdd42c3188e8aa5b50023b43b9f5,0x54a3a68a26ea29dac223e523f1d81cdac7310350b40c327a09da64a28a2c91f88d4c40f03a068ed5b4f7d357a4e43923f32940edb339b57d4a3a07b01cfb454d,0x318113727b3d0e442f10c21842292f588881c83413a13c8892b442c6c79908c7e3f9e8733c0d7d6202c308a3b190e81cb8f91f3d2771c82f23e4a33e4a23dbae,0x2631169d68bf9a1087da99a888056b7]) (by decide+kernel)
def stopd9_1:=stops 56 [0x45f807457ba105f82745fba0892fc235d17ee8e17e59d17e66a3f99aba2ff7147f5891fd625d17e3d23f8a48fe292e8bf3331fc6e47f1b9745f87d8fe103fcaf,0x162dd4162fc27c7f2c13e5fee38fe13a3f84e962fd62c7f2c90b70c3d862c5d8588fe582c4bf1592c5f96385f047457ba845fba905fde745fc0745fbac85f8e7,0x28385f842c5796845fde2c5f96f45f96c85f88f962fc7162fc0162bcb082fe9162fcb462fe5162fd4162f94]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1681 927 [0x6f2344c4063b183cfe35eccf1fb0f3b841e6f0e8655a2efd03cae0f1b894050eec1f8783c4a021dff077ddeb0779c1ddf0e81e674a021d6f0755c66fe133e177,0xce4fd07b7c3a1e512258e2ec3dae60f67909d41ec70d30807afc07adcadeeca2455e1eaf01ea734c21e9f73d1e91c71843d2e0f4784698c8423d28ef587a1d99,0x43ca07d3c187d1c1f3f1670bb0f9b83e5e101f273387c7c1f1707c3c20f83874a904c9048ea13198f476187bfc2183dee23664c7651221eef07940e302f683d,0xdd0f69f0e89fdd58308061f7716a0bb15a127f0fb780d4da31cce843ece15a1779c9b444211ea263b0f32f136c2278124c76c1f5f3466bd80f0fab8f62f0e89e,0x64ba8687edc5183f5e2335e1fa7664ba36b07e7c88cad3c0a0fcb83f1e183f0e067a76e40807b3c1f7f01a9e042921238e8993108767a6ca2e764c7630e9af03,0xb2145709978a8e2724c0f8783d2e041fd71182b87f3c518f4c904762734c401fc70c51083d1e15c61d8e30819b84c465e207a2d9f69b04c4cc98ec479a1fbf4a,0x20712b6088e1fef0ce3b0381f8f6b81f673a1f1f07a9cae7a233a11dfb41b03fce6c8526483fbe604cd791cae132f10fc3909d03eaef61f1707b9c1e9f079dc9,0x5b8b630801c88f9e5c60ff38f63394679ae3b6f288761fff01eb30210e204c41f970e81f2707abc4665e20781c675703fee8ca3b114908efb64e462f2381e65e,0xad14eee080dc6c61d35c603b0b98880bd981ecf0809c3bcc3688fa030f5f917b8c665e207cb9ec6100f8a3b0100b874381e65e26c1318401e28e8ec1303e5e0f,0x47301fa512d10f0406e0400ecbc489c5810203f65e2298ccac60fdf83f6ed78779cee15a283f3e28ec61f5f1978883e6e0f7f83dde0f6b83d0e0f3f889c4cfc4,0xa471964828a3b3d105f8420b7082bc81053983d104f8412e63241238823c2181043840fe468828640bc40ee6040de8ec4c904f440ce10205f30815c204f09020,0x9392108f8108b8421e447b0841c5041fe107b8333b11053840de1023bd107790323241606061ce11073bd80690837c20d72324129e8833c84eb0831dedce10c,0x8438e10df91890821b7086bc21a70867cbb88219777c431e10c3810bf842ee10b7842ce10af842ae031023810a78428e0c4843f4e4edf4427e4080426e0425e1,0xc25a60888dc223706083dda30882bc20777a222f14678889cccb4c10c110fb331110b88fe8883c322361103843fe04c76470c43ee043de10f3810ef843ae10e7,0x308608a9d8e888a7c47f456c40452e17f06346168e228f08a1c2b62c227f089dc1e8c2eddb4c8fd34411137844ce112f86598209f0ce22570893c224724447e4,0xbbc8d304611738a471063933b4e88b7dea116b8459e1022c708afc9115b922822373020ff698220b702ff4334c1115786104b9268c222377b98cd8e8fae93f98,0x9e77e88d1c233f08cdc525c9311e8c22f711a1197810a39d88c9c231f2045de64b4c1118b8461e1d411183845fe1308b7c32117bb4c10fd797a842120d7f4e88,0x867423c724477ecc611db845be2335e21576b106b84ffa23af023a7308e7c23971e8811c7811c3846fe1008ddc236f0214f1e22188d9ccc46846be11ab813046,0x37090bc879c4484e120f8482e120784688206024070c3089dc847fe0430ec4c447ee4cf188fbc23e71e8c3119af10af841be05e29711ef8047ae0e8d10411e79,0x911da20a5e88f9c23bf087fc204f08dfc23570c08c1c22b703a223f0889c66c221ff021970843d6f08839c52395426882807f10278487e0117f844fe0431e424,0x3b11091fc80e99c461e422bf1411439d11238d732612f41110390867c2117676284511ec106390825c091dc091bc24670917c9f58c88440ae041824570913c90,0x5f8a3a7a0bc8d021a7486224b7086598248724495e0489e46762ce688224a764c21a124f8a0925d1f8923c57eb3b1c784490e11f793cf1103840ae11c3846be3,0x10d78423ec0c445239ecbf8440be675a208939d8f0886735c1581886762248732281e317ac9d104fa3049be126b85e9f48cc784f4d104499e1263890c4495e12,0x49de35c779c10dba76133b13441e7889d8404a0e111c49fe3d127b84322824ef21243938f082457230314ac102f811c78199c462e61163923a224f30bd63c26c,0x19b08883c1887dc213f6162083bc20bf03b8823c54883f8819de894bc18c23971ae3a087bcc0687b444a4e46882251f018c251708bbc46810f3b111128789d84,0x4a1e127b8499e125b84a6e6121f8483e6611fb8479e34410441e61033811d7846ce11a3b0b10fdb9237d11938463e116b8459e0114b9d1133844be111796882,0x254f0951c253f6ee2698ce803767bac8c5c0c4a5e128f842]) (by decide+kernel)
def stopd9_2:=stops 56 [0x5fa8845fa8905fde505fa8805fa8f45fa8c85f88fa82fd40e2fd4002bd414b97e1fa3fa80fd2fd4502fd4082fe9282fd4022fd404497ea0234bf5090be5070b7,0xfc6385fca385fa4385f24385ba4385f8eb8fe3ae70bfdcb1fc97c7f25f385f9748fe5323f94c9c2fdeace17e11415e77e3f8498fea024cbfdc91fc35c7f501ae,0xad290bf0870af8470bf3920bfbc70bf8070bff470bf3990bf11f385f8e385f803857d0385f88385fd2385f82385]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 1654 1194 [0x51c311ca31eabf23bc91e40f37fe41788f4400d7d91988f91de46c960981e41a31d9446ff03d64b684511e8a664b7904c6446c58237f81bb1b288d8bd79bffd,0xc919bfc0f3fd16c995966c82c99e7072106976a3f61594275b3ef99163d006be033f4184c421d9ee4b2c764792383160bcd792337f81f96c96d9447cb3ac918,0xfbc9960f960618b40abe62d68ddede8d406476647928ee418cb268fe60e21b32950ff123dd49b72aafceff1846bc362d680d3cb5ac1badbc1a60a2160bcb04c6,0xd8e81c6b60191d1b01e6ff610e8b2d92c66231de46cb2326474cebe50195c4794fdeb407de00c8e23595620d422385da7dbed5e06576ffc9b2cb421de51569b6,0x8ee42343bc8d961d35c432119d688dbea6dac2f4ad72dc880f5e474d762d91d2359c03238dfe07e4a3b23b0ee50050f5b33f2f21371d1ef3f20c56ff0bc87251,0xb6c7e07b661a079b178e1a3b6c611e2ef265d33ae01471b08d18fd0700a3860068e28c7aafc8ec1315b2819b51f54d6637f8680f6cebc80703cdfe6c76511c70,0x30099e18e805b25182ec239607ba8765a1d892a45635ce0fac8e58630c03f7bea65a738299a1923b66c36d06b3d1441e851af4b8d2745da70472503c750a6245,0x47779ba88fb4b305476cb6d36d86a18c8d29440d9e76a78c6e4893f96608180347006cf648e7a3b77230c626a3cd03698b47edcfc96146ff00f00fde038ade42,0x6591a3fe76b196889b9dfe0d5a9908ee3a6c36c96cd6d46da6b2bc0d01a7b034c6dccd2684a3129c40f3ed7aa231b9621f944621933d2f6a7e803f783c02f7b2,0x35bd680298605ef3b1cf3cb57e509dcff266c230ecff840ccec46481325ca2108767b944c0e2e1e91f259e83f826071733713d0f4350ea2d476ab75da87542cd,0x34700907648fe967893f9de881e5803979a3e4b3458b603979dba09880397b303fbe83fe432b3f8cb9711fb09a607f564ce6267ac8bb1f989d689be8e48fee50,0xc826322883cf55325ccd1593d3621ceb976f1d8802f780c04a398d7c721923976e419e093b10e8b5b7b96613d16b267e510eeb1bd10cc2e009070e93f804cf00,0x5bcf0116e28c7a3fd6b48f944c0ec400e511a2c13297c89933d32443fa0ff90ca2362e5f30c1154c0fee520ca2ca56428a071876af0c910cb1911a2ca1942efd,0x8a902308daa1a0eb26b569bfca7136a170d291e46107f4002df2903928c583f9e940ec4e0e40b47b90f353345d93443b291cf7259e83fa2c02ab8164f4a205e8,0x143c59b6a06f3d235434b2154c4047f83207ca4c5a275db75c01f7803238b01408ff211447b68cd6595962c3e7d60064e53072642d2c8fe97a41a55a65a75a53,0x2339f8700ade403ef106916a281c17a2f67546b21c5e9fe918050f1e83f960155c96b9199f251d3d05e46d945808ff4566b911368bb03fe407dec85979f87cb0,0xf0dd651a6a10f90eace00fbc0fe7a31ae3a2e470c9eb641b22c849a4da050f1d68ba6ed4b30a02b7b31093d85e80a1e36015bc2291cf60103cb30b3a1ff2050f,0xb9626b75cb0d745c7620169e3d2d2bc26d4cd6ad23bed23f37891f83f9ecbe408210e1c607fc95564f63f00bde288f64b6534758b1084aafaa26ac99fb0e8d6f,0x9b4bb7297b5935b35e353d6c168d15b29b35a6a09ae2ba0805df3123008939b55a0ede6e26a1fc5bfcd4135c40bbe33376341df6b6721005be5d07dc95440747,0x64d791e40c01a798cca6200f2e1da1a9d5ab150baed4]) (by decide+kernel)
def stopd9_3:=stops 56 [0x4be0890af4908bfbc90bf49e8bf4990bf11f485f8e485f804857a4105fd2485fa40892fc235217e8ce3fa33a42ff7347f7c91fdf25217eb223f84d8fe13690bf,0x4695e11b40bf08d105fd208d2fc104697f28234be9411a4fca08d2fc236313e11b18bf2eb1fc234bacbf2311fc8c4234bf3391fc234ce4bfdcf08d2fc23422,0x12bd17f28717f28015f2a817f28417f2a917f28117f2a317d282249f0811a57846c22fc236417f78234bf8011a5f846fa2fc237217e23e11a5f8e08d2fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1529 1413 [0x8423d44c7618034f1b61009371263bc9467e52049b83c91dde503200f2e606063ae1cfb00c03cb9931d8583a59d4881948e3203cb908767b928d923684c7647,0x4718b65021325d90e79c4cf76762290c2fe3a068126e59291eaac98843b3d8c401b263b187731276e93f804cf07923bb33b128bf940d0295d1f26742ef380a57,0x7cad080c57754a4772c401a7816ff3b0732f0dde91fe4981e48d87647a30394479400d3c3228c2ed923ca3b14c44040c46e1310034f01e8b67209b04c4cc98ec,0x594cadd2d3c055e124c4ce8a3a6bc604ff00c9caf0a02af9148e50bb592cb16ce1fb8c0c8e3b441068379018ae4b2034f66616e569d82ad09af6aa13aaea180b,0x45739a9a6ca0103c7b23a01a785c6880087c33db00abe030c8ec60600d3c6d640d647651b251d0314cb62ca06afd988c4aa00abe67027f900d3d9619ebf02af9,0xb7cb38860a2f071a89a0ee91aec89bfcf918f25159a606330ac8f414430069e614c40c4532d8d9296c74d70149e00abe0069ee7180527b23b111f206308e3,0x6f228ecf4a241e946239e97fc5319e021bc7a30c998f50c3a8a7f620d53218aa4d72034f2fa916b028bcaf6b7937ab4f9116716d7bd233109469476332d4034f,0x1fbcbe11c9196de80b772bc8ccfba394fc5a91f2af4c8421d8267a5b1144c80cf4b7ee0e51182f010de0c82caf6473ceaf6dd317a093f1476377efd810b03408,0xe98c8b20eb33b94ccba647e89679cf4bfeed364665e8ef32316443a8b1206745b1456083d6d6ce09370e809df648e7a3b0ca241ea265b280b777c43936eca3a0,0x71a26b8eb08e34412b727a59e97fc5900bcecc6c948e7a2c8c3a6b9d309540fce23a61030c9ea0623917f8a2d965dca765230188e40b2965dfbe97fc3f219180,0x236d44d4ed10eca473d1d43a97b020cecfcdff14c4bd2ad17f55d1900ddc55a2f36d2dc51358f13d714ed291eb812ffa749318bfe206786440793dc89ea0189c,0x7fd0a66732de48fc62de51b24609daa1a06200fde3d1d59896b48ec5ff1033c3230ec049f8f4d318bfe7a09918651e97fc5900bceccc82c8c5ffc81569ce51b2,0xf8262b6bd01bb92b4bfe27686208b1b1b3a202cfccda51dec516741314356b41319e191876024dc7b914d4df8573a5661881c8fd882aff86fc237ede4331b1e9,0xc0f94ffa0131cce0600dfd9238d95ed3913f92880f23b2e50078e38dd68d7b01eee45e1c8e3aed0c0ea6760167defa82ab354402cfc6588b4bb43f4ad1d3ed2f,0x404bf1468189c51a1d7b65e012fcd92d90c3ab216b292ff200f1c27c025f842039ec7e016bc5a02c59013ae1d4fcbd088fc0d36f60078e0ca0263803b00bf9ee,0x5a465a2a9f34d65910801bb9db58c4118910473b5e9fae05d670300c5ec864a302fc94431651d03e5d3e1d002bf16c8447e068025f98a210c7b480f1d9e749f6,0xe0c01a1cce6731d41ec07c806871e91a7c071780127b25b01afccf47b13e038bc84b3cb13e038bcea0a37290e80d7eb602f76234d98e2980d7e1855d8a498fd4,0x37e0379d9165d034399027d099]) (by decide+kernel)
def stopd9_4:=stops 56 [0x84495e4563f91584497e2da3f8b684497e4ca3f93284497ef6e1125fca1ed2be5042bca6c7f945365f8968ff284b4bf9508bf9500bf948ae5f8888ff28444bf,0xcd8fe33718bf1bf1fc6fe317eae718bf0811257c20892fe004497fe8224bf1c1125f800892be804497e20224bfa41125f820892fe304497d182249f8c1125f9e,0x21ff2fc6247f189045f848c57c6845fc6905fde8c5fc08c5fc6f45fc6c85f88fc62fc7462fc0462be3502fe3082fe9462fc1462fc3847f0e18c5f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1791 1551 [0x32f8750048714685da09734032f993eec70090e113fe43281a161fb032f90ed16879a82cd088613eefdf60121d92d8d7b27c0f752507769f03d838dca438ebb,0xbae653532d3d914267b6621922c0ee805d764a27d6b44073d030058e29918649aa5bdd5913e36b1bfc99fe50c8180ec3aed90197c27403c0f94f8ec090ec9632,0xa9d904b3f2adcc4063b2e27d9b43e442fe21830d74e3513724760537874c4d11e8ec3d732087b6840f20805a7814549b40f6c89fd63aecf6845ff247e065bd80,0xa6c0681c1cc00ddcee669b3a846c040e0ed7cd031dbc20aa764116f402d3c0e879a0aa72468b8c698c0ec05a7933861d97f40aa73a805a79b2523b3688767a02,0xc2e748019787720181c20065e0f48e2181084ce9005a70ee46fd802d3801978f402678ead5432ea98681e97b5d3438ebb015ae1aa562a93b9169c6e5296af6b,0xa47c96afcba8421d8267a00d1c819d20068e1dc808cf2033d0068e0303b20b2324032f0ea00c0ec944c99dd8fec0c0e669ff2c1606cd9750032f144210ecf731,0xe5af54039b8b34bb7dc885fc60067e4cee96591d8019f81b33d1d87ad84cec9d0067e03e40c3d0068e0067e0467b297f1906154511961003470cb208cf32ca26,0xca230d0173e030c9ea0763964e1c58b3d2c076398811cba2ca598410bbf7dc8c074cb20ea612267a2c89b23380377083d80fb5b655a3106318c32e74861d00c0,0x6193dc8654590bf01c0e1002bf003c73186a0680e07286864f7222cf475064064b99c67e4f4064b84f805af0dff3f25239e80c976443b903a80b9f01c01bfb9,0xec45a65ac090163d991b38024f00e371d6a468058f1ec29372ea12663d2cd42673ad48d0109e58d23864bfeee4433c050fb251d3de70143e038062f73c40287c,0xa8118f20c8ce49acf03b0a6460145cce00b1c0463c074cd80dc805172e689d166218a31e808970e80de70dfa0112eb2dcb0163c330c819ece038dceaca59feba,0xa03c01bbb207c946c8c01a3c3b4350c8f5aaed49b58eb585312031fb323f4052390b53b4031f9834772ffbb988420208e1d17f0089e40411d15b9292f4051722,0x8b310b2454a0bf5a968ce1e063baa807325b301a3cc580c8f640a86494b441e960be220ed7b01878a3a7a0323c232b2c1fb034784217bbf7d8b3320728583b23,0xec359101f905ada3462318436417a30443c1d946986805ef07c838fdea19d604a39038fd9299b7b3b00bde57e4c838fd94fcba91f2588d3190847a51deb6cb11,0xe00ddc0189d91d8845bd1ec7f9291c7655430bb509f590c8cf1d00c4e7ed1a5cf6308779030e5a0408b2cb409eb431443077aebf10f9a080a7c3a01e1d9239e8,0xb006ee03ca643947619034d9420409986c944cf90d0b0174c4c0abf083c7e18062708676f600f1c58087433b90157eafa0313980e2288f52ca4cd50d4596ed01,0xd44d5ad11e948e3b1d4300fbf354834c80ddc511af54dae86e0a564487858a2d3073f7fcdc12ed36d6ec51353b50c101f7e5ad291eb01006ee67731140d23418,0x68ced1a471d006ee03c0f9328a31e8030f0ed027436d4ed1801bb80f04c8cc91407803771607c8ec598620996888d640f006ee03e67b6bb45686387c7231462e,0x8e994518f4014f876b31d04dda47e3006ee03e5f2319221c091f801bbb2301d5b33f2f50247e4c18c26ca062b6d5a11e62c8c22894b438c3b0128e0303ace61c,0x9aca061e86a255d100cc73d6aa658a34f35191aea3b45302ce3160ebcd6c6ff9da200ddc3216aa6b362b5ad9a8d880cc73869477afc59dc81ca210b4316b63f2,0xc8a62281807171de5b3f8c3887721e7a06ec8cc87e45d8f4036380ddebc390b18d311e]) (by decide+kernel)
def stopd9_5:=stops 56 [0x82fef522fe9402fc2447b1951fc6ac7f0808af0508bfbc08bf0590bf1c08bf0008afa408bd2631fc113197fba23fa348fe8d208bf2071fc1082f41082fc7fc7f,0xbf0020afa020bdac3fd6105fa358fe211acbf0af1fc2bc417e2ba3f8815d2fc4147f105105f883332fc53c7f14f105f8822d2fc2522bccbc7f0b31fe9422fe94,0x940afa108bfbd40bf1711fd63c7f4231fd0847f0820af8420bf1120bfbc20bf8020bf1190bf1c20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1804 1716 [0x519f9481dfe01a1e00dee637b452e0bfd9e8ec3590c5318a21b325cb610ff2389ca301e4453d884591db2c5185932b22e8601c8eaf0723a06300e4700ecf0efd,0x4020f8451d9ee4a21140c5c74a06c0819269723fed89fc026783017ee006de3d1dba04b1c517f281a066fa38070f640963985d3b74f732db0037f64077f80db2,0x6b54275aabec66ea8037f3e69c4202e1c47de04bec4a34d37d41c944049bc5331c334cd6d94084c8b16419e6f0a6403bfcc183a1c8617f1d1903bfc0075711c7,0xcab48c6006fe28c673f57031007570e8dec3a1389291c610037f0199cfc5aa22ae95f0083e10070f01b0bd2515d47101ca34d37d83060b877d63825901bf8130,0x1bf864ee09a7002bf126911a4009ce282880dfc98c186c4304d38de3ba7c044c34eb4f35137da10f2244c5981b650037f6432503664e25148e3550e89817a79,0x9034bb201ff16d1fc61d30420b22247c8e8794f4045b9dc7c998ff2816de0e8187048f91d03006bef405b788e353a86c0269c51196024d1eaee4d76a0efd4834,0x8fe66430c6fc02d7b2472880173845803f70e82f176a802770ff23e4400b1d999035a8027714b79f5299592cb09cd2244f1143c528e2cb0c4832e0c7cac83d3d,0x465de7d158169863419b4412ee68e58044f0bf8b2a0357c0cf00dbe28c0107c3648f942ca1d485e0185550247c51126251f1156a68856b6700b5e1bf328048f8,0x20b2f33bad58172e10920a6a86711b71c9fc026780c036f805cb88e7a3b75648e89fcca55eb75caa03bb8083e43d405cec86025dc4726c49c14105221407772,0xbbc8834350614519648e5e037dc7a3b2a89c0b11ee4b6fd847fbba23b6fd0e954c889aed402d798015f809b53232953513a2820805af238d3cd4ae0b5231c0ce,0x725010073ec4c723a064732039f003df0efdca2882d1960b978801cf86a7a3b138b2462c8ecb6cb847fc8427b90f281c62332b3ce87721e4729e807973623d50,0xe3d8db81a5da52346d6c9910041f2678383d94fd984a065ec0107cc02a71575c1c1e005ceca020f800eaec88a3b3d1388ceb9620054e6c8ffc8ee5162c9959e,0x3fada038f3b74f4dbb034f8db8ffa228015fb2049f142d3a1080f310038f00bb0a620093ecfbcc7f1b531625020448a65e00e3cc150153b2975aaf50093e23e0,0x6a56a76b06b1688069b985c132db393f80d37006df00b8f0070f1e8edd1388b1d170071e0057e0078e6c8ffc8041f0049f13fe48e0794038f30036f64024f982,0x19d06ab10153b3715ee8969003bf2262125830054e4af628c00efd9108cfcf79383467b4bd826858b0054e670a8d5755251bae00efcdd501c7928015399716ee,0x6ec6305a185f658531148fe5c0834f346238ff3b343c968020f923432552d00efc9198f90c01538b0077ec91c037b8740c3cb4db1504500efc919779f46645e4,0x78e0057e3218bda564e633e4daa0eb5d2beae063a00dbc0107cd1b0dbef2b2a390a2964057e48078e2a8546101a9ee72ea41a0e9e6a568806a788e420802bf32,0x95122186435b3a28ea415e6e4303e3981b340e186732712c2020be23b3279c20d64ea2bedda4667e00afc0417c6430e352b91fe4020f8401bdc3bec4e24a4700,0x5d9c455a92fd9340c8f8077f03c681c30de8fc015f801e3803bf8f7999d2dc861803c7002bf646a8489ace47288020f88348b475b264028e00f8e07a8c7b0ac0,0x9b4a34fb503414b5d5ad5cd68d0057e193b826bc00dfc490be6c66ee6341b51a187727c8d44069e348ec146eb8a5ac2e21d238041f1601dfc26ea1a8f82bf32,0x60201c47c8e818efd0100e23e599e30e88e87721e7a2197f103764701e38aa757ac55862882d045aee49085d09ee2ab0afe202bf0db8c043470d92209af1bc77,0x85f0082f216532fe9dc860217c472f84fd156c55c160417a081a5043042f848cbbcfad1c02678a2fe5036054ba3bb3d2f45d3703881db68f9f423f10c917a20,0x371a8062f083cd776640455d1370317a0c1a5c43051f8aa3a640c5e006fe0147e6ac55dd14617f0089e14c4478a00c5ec818c460954a3a00fdccd961a8]) (by decide+kernel)
def stopd9_6:=stops 56 [0x1fc704297e38574bfd03fe81c5f8e2072fc7642f47642fc70f497e2123f8e1092fc4ec7f13b1c5f8e2692fc0422bc0482bef002be0002bc0642bc7002bc4d46f,0xcf217e66e3f99be42fcbc47f2f1c85f88f842bc99c7f58d1fc47e117e23f00bf16f1ed1547f3bb1fc20e2bc7422fc7482fef0e2fe00e2fc47c717a38284af085,0xf520bfbde8bf81e8bf5931fc5ac7f1bd1fcb847f0990af8590bf8190bff590bd1ebc85794f8fe53f90bf2f31fcb]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1927 853 [0x79a912387d5c3b370ecbc3b270ec7ce9ad8608ec5c8761e40ec1c875fe1d7b8740e43657034df30ba9c2cd70aa5c26df0911ce1087f7cb33f8a62294889475bf,0x1d838190aa9c6c48ae4876ee1db7859848e4fe59423b670ed7ce8c321a38ed5c3b4f0e35c3b470ecfc35ff0d48b21d7f875ee2dc1c3041d059be154f84dce122,0xb023bbf3a3bb702b0774e43baf25fc774e67535223a0f20c1dcf88e35ff03b0f5fc2210e82aaf09bbc18b1dc3b970ee3c3b870edfc22270d4887f9cd9bf45314,0x8a471c6b85fc780e137f877fe1473877ee43274742e41bc62c300aadc06adb25fc23c423bef11f27f1df3877be1deb9d17f1dd785b8528e3bcf257b0ef1c4fe5,0xdbb230788e48f0bc3c27210f0fc3c371447a30f0bc3c271e68f07c3c170b5bc3b2fd143bf703ba72612bc762e5fc5312b38590cf0b095fe23ba70bdd19e11e07,0xd145662228e9ae5da2b0e11e3f938b3dc3c7709c7c3c6f26b31234c3b1f3a67b4f976883c6767c78be40f15c3c4f2439598b0f11d7e8b14d7362ae724d662c0b,0xe23cb75fc23caf0ab5c3ca7091dcafb14218f656823c47250f27c8792e8c3ebcf48e5dc24fe8791e0376c46aee11d9383c743e4f873d28d11757b2ed0f21c22e,0x2fb12f311dfb7f08f41dae92fb1283ccf21e7f861d978576079eebf8479de43ce70c879be181e6b8799e05afced7d8ab8bd8f31c3cbf21e239bd23f451d35d61,0x3d570c3d4f02aef46247f0f31c3cbf0ec0e1f8f0f51c3d3f0f4dc3d2f0cddc7a568287a4e43d1f0f45c03cd7150ecddce0d39c5f621fef11c749fcbf840c7a1e,0xe6f80e3d870f5fc934631caa050f5dc3d6f326157f8124398799e8fd8d18ba47115408e94572395408e8f59c3d5f2157b99253d8f35c464730f12a8124c7501e,0x223dbf30e33cc3d9f0f65c5f823d5f0f5bc93ce87b6e156b84e3e1ed78561e12478bf041ea7981e279203da7018f67c3d970d8bc5f223d8f16a882b0709c1c91,0xe4ee238a70d97caf1a778605e978843b3d158b8492e2fc161ef391475918788f77cc928645f820f5bc0f75c861d9f9084099ed5e61220f73d8588f71cc3dbf5f,0x1f87c6e0719ecc61e2b8735e2fc11f1780c7c4e1f0f90f85cc81eff9d68e378f13f83e0f0f81c3dff03df70f7bd848b0e33d6a897e0b0f57c61223b4727e8748,0xd7be84564e158f84e1e124f9af91571bda43ce701c1e1b914753af8788f9bd7d0a4e32be45840bcf65f823dbf0f99c3e5f0b3dc3e570f93c24772465c47c8e1f,0x2eb70acbcdae3f98e3a4fe5f425f225d6247cf4761a1f4784ebb5f2203d7721f43930ed3d98af1f2fa1181f3fb0311f3b87c7e1f1b90f6fcc18c0f59c3d7702,0x69c3642303aff0ebdc3eaf0fa9d88097008e82cff0acdc27470929cd9094f63d570f3dc3cef0f19c3c5f0f0fc620287d3e1f4b903d67321dab8744e45f4232ff,0x47031983815a384e9e48fb3c3ec70f45c074c996161f5f87d6e8e1222e8fa1c3dd732b159f8495eb603cff46861b2143a8a2b8ee3e7f0f9dc3e470f73c3dc70f,0xc3c3f070fbfce8c609880887dae26314267a3da18171f7b87dde33f18c1759273f0f5e631b63ee70fb7c34f73aa9918fb5c3a3d8f0c23011187bee1ef7845ac2,0x747c5e101948e5ae23f2f0fc9c87e3e69cc5a3e3102c259f1f1881741c6f87bfe2bf273164e8bafc6c569e1ad88320f47c98deb58c40461c4627213d8c3f170f,0x682c3e9f0fa3c38e70f85c3de70d81c31474c4441683856ae13bb8496e8384a270faf87a4e1e838793e1e439eb50fc7c5a222fe0fa5c183e070304714671e4b8,0x88fd7cc3f570cee87d7a1856ce239e8e87940c7e9e771d0fd1c47ec3f3f270050c277f11c763a063f377a380247b8450e98889070a1d607d5e1f5398a1bc7745,0x1af101fd7810198108fe9c3f9f0c03f970e8fdfc1fa2071f9f8a22340fe3c3f8703f7f210d3fc0bb3cc85a2e15b784f0e1263a38ecf62b808fddc3f6f0fd9d8d,0x611fdf810fe7d990b328ecc35073b2f168f84f2e229160c7f3e65fd20c2e8ca29162388a3b3d1fdb842fe01b0876c48e1dd6713c78f4761eb2d1117f2887f0e,0x6be1d1785e1d87460f1fef80cf4a284772ec7fae1fe788c43fc701e511e8ea2cf11fdf87f6e1fd3990fe3ca351433bb21fab87e8e1a879d3602b770933d6d9dd,0xbc421d9e940094561003cce400712088194757a3fff03a21933d0ed9dce8624610ffb8763a063ff7123092708efd04c8c43fef1e8a62750ed21ff38746432187,0xd1b89f848eccf1d179e8ec3d6b208570e49201388d1007c0608a004a3aa411200b85fc740da411288a30e9400a67c822876de7516c091c9c44729e1b33999eec,0x40f307f5e28ea492888572e1277ada283ebf47750eb88ee5a22c09890842b8f0939d6c37f65b62401f1001c3ae262623fef0ff1ce900bc217f1d20111876ee1,0xdbe12839d91c7584772d11604c66180574e127bad86e9c8584805e200b87584c4c47ffe1ff39d074e70201f88c5fcb4c4131d01fcb90263a8573e49201b88cc1,0x810e203f880ee444a31c6a3e182fa5e210ecf4894480de080ce8fc80be4206a2e169b898848e5f623a0640577a4c42472027999e30e88ec7a46a21e404701885,0xc3a40b711ca33902bc608398407f101dc311cc2040c80be03a20538813e111d32fa23a3ce2475992ec7a3b0d2d104409722036c8840873ab0811cdf92d120478,0x1033c2766012a04cb6ce51d03039021c4c02406711c7d868046fc6f930088a2206381f7ba3ee8df8d009445181f8b8a3a5bc2c40bf0]) (by decide+kernel)
def stopd9_7:=stops 53 [0x4bf2611fef13097e4663fde2332fc2402bef402def4027ef402fe04227e0422fe0482dc56c7f802b65fabfc02fc7647f803b25f89c8fe27300bf09e8aff508bf,0x4bf0920af8520b785209f8520bf1d3905789b8fe26f20bf465905f9028fe40b20bf0bd1fc2f6417f78bbcafbc10afbd08b7bd08bfbd209fbcb065f8be8ff785f,0xc1bc2422bc7bc7f1ef845fc27c72fdf16117f08574bf12f1fc4be117f08efcbf1d51fc756117f08ba]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1529 2074 [0xf5b7e82aa4aebb0ce9906f39dd976120c1775da731a907231de44138e0049e01bce00c3e6ac5404e3b6a45aeeb319e2fe0113cf59aa5ae2f928c0107c03bfc47,0x3fa58d2ec2f662c85b2339ae50361d35ede3bd601b0f0b27a01fbc1ec5565e81b656392d2c443e3e436053e1244103761e58758d708f28f50315e22fc966b940,0xf71d006f7063219d8bfdf6e98d5ca81888e070d8790801638401bdc2c80277026065bcc94baacb0cc0c81206935ac5a0f3a4c08818071f00947080c7601c7d92,0xb221843146da8ee40e8130366056d04b8bc362e748e1b6564037b9136f86a04ff82d8447b4cce38c1822f04ffab21cc443037b95c5ec054e28e8041f009ff0c8,0x5645a16d06c7d97a97985e88625792e801638320950c830027733196aad074e6112d4cfc367a7432210c315b08831088c35b17422067cb818d58058e5fd19031,0xbccb61aaaa6ab217faa802c733ac097f216c469901638ed1419951dd7711d41765a10058e2be1cf443aa04834934ab4bb7f21012fe1003906c9c5c54405a9cea,0xf2c5038c3185a8c61e761586230e8794f402f7b2477607e502621d11e8a65b1b2c2ba8c518bed631079c141eb62cfc4763a0602ddc0283d923fa7b9409887443,0xfdcc045764a106a00e1e42e3a90115c638a302ae0b0070f321d68fec08ae113fe460083e005ce034ccc8bbce01c3c1e2f06cdc210ecf46ce622388022b87583,0x613dc55b15d04104e4957ab362e9bb1c79f1b61e37461b3f010973acf15b0425ce956a0c084b85fcab5d101b02606e8b88b64ba01fb831bfc8a630ce01c3c3a0,0x8b5b534cf147e0ac221d87441e7a311f23a061b6f3bcc74111fc806d9d1e40f972cf43ba0133c2fff50197e02aad72c2e87abb55ccb602b3c2fe45a93b95728e,0xfe59d646fc300e8e4036f047c2aaefb918401adc081874dcd634c79d98740c035b8403e18740c7601add923fa4981b77088f86d7c2c9ecbe46074761d16c30c9,0x1fdc7d99ae17676102bfada1d644301b795c8f8919779f7d8a63303303060adb4b806dfc6521c36becac8057f0600dbc523eb5baba298e8063007470c08a2978,0xfd85fc0a3b8300a5e2ae6106a96e5d14c60c15b52e1e4f070dc39004cf060289cf59ae54935d02bf8b031900dbc3ac015fc6d0a4241e6347dd8e80afe44ff94d,0x51dc8b4ab5d028ee752b0406e3c1998d94372eb1c022f2ecce8ff15372199600a5e4de5a0ea1c20bc357a10c316f89186519c3ba014bd9291fcfd401c81f3d18,0x46e410dd39d9948a2b49987584235c6407978102f1e8ec2a2988f726602558230ed2a84486e591115d45812be27f16b8840ed8795d186e5c00fdc00b1c0257cf,0x5e0053e1d030068e0080ec91fd6ca6a8860080e635c750c3a6cbc40101c153d1d8a62c8ecd9447a4463dc87940e3118400a39479d8f4049b83c05a78f48f9a0,0xd54c60aaac24714c5923b30022fe0113c5c6a1658b0083e060089e17f42178b8075711c2a498a90e44b842a44623e56d5e34585a10628e81e71bf1da44020384,0xe0a947754c5ab15d806ab95d44503cbd909341780757546822a4503cbc768ab62c10826077f919b7b4510861d00dbe03603ab8083e55845f278f3807570843b3,0x8dee3b40fa42c203f01bb70117cee040f165833fc13e71658113c89b5a134431948f8b3e2e289268ba31638dde3b68f94208a7080dc06ebc02c74168bfa74114,0x8a976b56c06abad11462520a4c2938b08234e2e68c283270d2a367]) (by decide+kernel)
def stop_d_9:=(((stopd9_0++stopd9_1)++(stopd9_2++stopd9_3))++((stopd9_4++stopd9_5)++(stopd9_6++stopd9_7)))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 stopl9_3)) (LA (LA stopl9_4 stopl9_5) (LA stopl9_6 stopl9_7)))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:445=stop_d_9.length:=by decide+kernel
def stop_d_10:=stops 26 [0x41be10ff207fbc3fc01ffd0ff907f11f1fc70fe006fa03f881fe90fe087f8c3f8448ff287f08d1fd20fe707f503f961fdd0fe1fe3f8748fe787f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nl:=445) (nx:=stop_x_9) (stoph 1092 752 [0x3e4b2d55110597eb64b53f829c25999b4498863e4b2d31624e24fe58cc587e5de60512041eac7c965a590b6cac859631b5eae63965962d025965fb1d0bd225c7,0x88c965b169164d57d4c976109a6c26fa59658b6891c8e432eb9141611f345a53239f725969642db265964ca2c2ad8f0db11a59658d5096596ee2019c45bb5c36,0x7ab4b2cb1f116a8c4eb4f36d3141611f24289768b76fb90b2d8b2cb6fad8a241b4a8b165bb639c644cbd691c2cb2d9161e15944721795daf568417cd777db945,0x1f25a097b0e7dca2c464b2d8b6a4472651969a69b6be6959a7e6bb27c4b2cb1b5130c1a0d0e891105847ced695e0b56bbc965864b2d165992cb46d48d80d1a6b,0x649f123e4b33428e5d2cbc54582b650e4cbbd5fa90687bf69cdb8989482ecc51c965864b2d8b2c3aa572b92cab69b46fcd298556e25c4c25b369795aaf314161,0x4ed7616650d959a405642cb592cdb59b360b7fb4cb04aa13487dcbc4db5d9ff34389779a59202b27141611f26f898f0ae6fa4db920a27fc992dcb7037259964c,0xed9ed9f47fb4a4159f899e31d05137c4b2d1210f2596192cb4596c45a49a4dab9a416c26adcd2884d3147a0e74305b09b31097eda5d8697a0882c23e4c0133c1,0x1f5b1d784eb4f34b3e4725a5a2585a27f02cb634e10c8a2a216b26cf6df6d00259d5a4689642610e8a31f216c9642d9eb15cb3165964fe2474c2cf84b22d44d7,0xa7433fe58b119564a1369b78348019c04b0135443c0c4b53f84dc26e2260225c7c965a590b59495a99a366c76e46f46a2304a413244d9147a88958965965df43,0xfca2d4b725c46e56f225d06e16fe691c3d3094e25f09c027a0ef02880c751851d1c965a9e392cb0bfab2e6ac9d30a88daade4d20849b12c84d413a065f141063,0x753fe7e012de34bb2d5c908726265a69a5a6625ad02e9c70889fd2c85ac9965919ea5b5e6ba4e0e2a25a89982770a043be0c7c965a5159ae428d48da426b4727,0x392cb43d51d5a44094a2598f6226609c62828a3238b89d00a9fc3b112cc544b8e16d94d90f34fb5854d4e5ad61ab7342b07e1146289b827f0a243cb8a5e2b28c,0x79e152056215c457e1c8754aad564b3fa12d8ecc72317524d42d52d7ad698dcad285c7cf26a5f5a48095425d8dde2758a1a2718965a5e21f6629d8aaa2b20ae2,0xf3042c23e48912cf812d461752be28a27fcac815022786b92c8acd6aac98ce0691cb2ad19b5476939b59bbdbd9a8b42051312c86174c4101fb8de13d051614ac,0xfdc65a69be40e4b8f9fadc96950e4b48872c59795469a3248d509ba10959ab2b7f3522644d710641c52910fcd156c5751610591101fbb2aecff9d044f504cb43,0x1c58569160c592167c7395daf54cb4d353b54341935db6536837234d8de6d23049410a712f04d61394520028a8a6e2a68b2d22c18b242cf8fc829daa1a044f00,0x133c35da9a6a568336bc6c96d16e4d8de6d22849410a712f04d2139467f40051514c454d]) stop_cfg stop_l_9 stop_n_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:26=stop_d_10.length:=rfl
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=26) (nx:=stop_x_10) (stoph 20 752 [0x32596192cb0b2c2cb9784b2d8412cb]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 18070748515690755882
def wit : Circuit := ⟨[⟨.or,[3,1]⟩,⟨.or,[0,2]⟩,⟨.and,[0,3]⟩,⟨.or,[8,2]⟩,⟨.and,[1,9]⟩,⟨.not,[10]⟩,⟨.not,[5]⟩,⟨.and,[7,6]⟩,⟨.or,[3,0]⟩,⟨.and,[4,5]⟩,⟨.and,[11,14]⟩,⟨.or,[13,12]⟩,⟨.or,[15,16]⟩,⟨.and,[18,17]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 1) (p1 := 33) (p2 := 35) (p3 := 39) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128118__k14

theorem PEqualNP.Outside.V_meta_128118__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18070748515690755882 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128118__k14.upper, PEqualNP.Outside.V_meta_128118__k14.lower⟩
