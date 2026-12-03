import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127870__k14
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
def g_bank:List (List Nat):=[[0xffccffccffccffcc,0xffff000000000000,0xaaaa0000aaaa0000,0x5544554455445544,0xffffaaaaaaaaaaaa,0x5555555500000000,0xeeeeeeeeeeeeeeee,0xffff0000aaaa0000,0x3300330033003300,0xffffffffaaaaaaaa,0x5544ffcc5544ffcc,0x5555000055550000,0xaaaa0000aaaa,0xf0f0f0f0f0f0,0xeeeecccceeeecccc,0x3333333300000000],[0xfffff0f0f0f0f0f0,0xffffffffcccccccc,0x5555000000000000,0xe0e0e0e0e0e0e0e,0xffccffcc00000000,0xaaaa0000ffff0000,0xaaaaaaaa00000000,0xffccffccffcc,0x5555ffff00000000,0xffff0000,0xffffaaaaffffaaaa,0xffffcccccccccccc,0xaabbaabb00000000,0xfcfcfcfcfcfcfcfc,0xaabb0000aabb0000,0xffffffffff00ff00],[0xffff003300000000,0xffffffff55445544,0xffcc0000ffcc0000,0xaa88aa88ffccffcc,0xffffaaaa00000000,0xff00ff00000000,0x554455445544,0xffffeeeeeeeeeeee,0xffccffcc,0xaaaaaaaa,0xf0f00000f0f00000,0xffff00000000,0x5050505050505050,0x5555aaaa0000aaaa,0xaaaaaaaaaaaa,0x5544000055440000],[0xffeeffccffeeffcc,0xe0e0c0c0e0e0c0c,0xaaaaaaaaffffaaaa,0x3333000033330000,0xaabb003300000000,0xf0f00000f0f0,0x55555555aaaaaaaa,0xaa88aa88aa88aa88,0xa0a0a0a0a0a0a0a0,0xf0f05050f0f05050,0x5544554400000000,0xffffffffaaaa0000,0xf0f0f0f0,0xfafafafafafafafa,0xcccccccceeeeeeee,0x50505050f0f0f0f0],[0x5555555544444444,0xffccaa88aa88aa88,0xf0f0f0f000000000,0xaaaaaaaaffeeffee,0xffcc0000ffcc,0xaa88ffccffccffcc,0xffffaabb00000000,0xffff0000aabb0000,0xffaaff00ffaaff00,0xfffffffff0f0f0f0,0xddddddddcccccccc,0xffaaffaaffaaffaa,0xffff555500000000,0xffffffff5544ffcc,0x55445544,0x5555555555005500],[0xe0e0e0e0e0e0e0e0,0xffff5544ffff5544,0xaaaaffeeffeeffee,0xf3f3f3f3f0f0f0f0,0xffff0000f0f00000,0xffcc5544ffcc,0xffcc000000000000,0xffff0000aaaa,0x8888888888888888,0x2222222222222222,0xfff0fff0fff0fff0,0xff000000ff0000,0xc0c0c0c0f0f0f0f0,0xffffffffffff0000,0xffccaa88ffccaa88,0x554400005544],[0xf0f0f0f00000000,0x5544ffcc00000000,0xffffaabbaaaaaaaa,0xffff0e0e0e0e0e0e,0xffff0000cccc0000,0xff000000ff000000,0xffeeaaaaaaaaaaaa,0x55445544ffccffcc,0xa0a0f0f0f0f0f0f0,0xaaaa000000000000,0xf000f000f000f0,0xaabbffff00000000,0xeeee0000eeee0000,0xffff5555aaaa0000,0xaaaaaaaa0000aaaa,0x5500ff005500ff00],[0xffff000000330000,0xffffaaaa0000aaaa,0xffff554455445544,0x3333333333003300,0x5555444444444444,0xaaaaffffaaaaaaaa,0xaaaa0a0aaaaa0a0a,0xaa00aa00aa00aa00,0x3030303030303030,0xf0f0e0e0e0e0e0e,0xccffccffcccccccc,0xaaaa0000aaaaaaaa,0xa0aaaaa0a0aaaaa,0xaaffaaffaaaaaaaa,0xddccffccddccffcc,0xffffaaaaaabbaaaa],[0x5555ffff4444cccc,0xbbbbbbbbaaaaaaaa,0xffff5555ffff0000,0xf0f00000f0f0000,0xfafafafaf0f0f0f0,0x55440000ffff0000,0xff55ff55ff00ff00,0x5550555055505550,0xcccc0000cccc0000,0x5555eeee4444eeee,0xaaaa0000ffee0000,0x55550000ffff0000,0xff00ff00ffaaffaa,0xf1e0f3c0f1e0f3c0,0x5544ffcc,0xffffccffcccccccc],[0x4444cccc4444cccc,0x5555ffff0000aaaa,0xddddcccccccccccc,0x3333333322222222,0x7777000077770000,0xaaaa0000ffeeffcc,0xffcc5544ffcc5544,0xf5f5f0f0f0f0f0f0,0xaaaaaaaaaaaa0000,0x1111111100000000,0x5544000000000000,0xaa00aa00aa00aa,0xffeeaaaaffeeaaaa,0x5577557700000000,0xe0e0c0c0e0e0c0c0,0x5544ffccffccffcc],[0xffff0000a0a00000,0xc0c0c0c0e0e0e0e,0xffffffff0000,0xeeeeeeeecccccccc,0xfafaaaaafafaaaaa,0xeeee0000eeee,0xffffeeeecccccccc,0x5544ffcc55445544,0xffccffcc55445544,0x5050f0f05050f0f0,0xfffffafaf0f0f0f0,0xafaf0000afaf0000,0xaabb0000ffff0000,0xf0f0e0e0e0e0e0e0,0xaa880000ffccffcc,0xeeeeeeeeeeee],[0xffcc0000ffccffcc,0xffccffccaa88aa88,0xffffaaaaeeeeaaaa,0x3333000000000000,0xeecceecceecceecc,0xaaaa5544ffee5544,0xffff557755445544,0x33ffff00000000,0x50405040f0f0f0f0,0xffccffccffeeffee,0xaaaa0000bbbb0000,0x5555aaaa5555aaaa,0xffffcccceeeecccc,0xffaa0000ffaa0000,0xffffff00ff00ff00,0xaaaafafaaaaafafa],[0xaaaaaaaafafafafa,0xcccc0000ffff0000,0x55ff000055ff0000,0xffeeffcc00000000,0xffccaa8800000000,0x5544ffccffcc,0x5544ffcc0000ffcc,0xeeffccffcccccccc,0xffcc554455445544,0xffff0000eeee0000,0x5555000044440000,0xddddffffcccccccc,0xffff5050f0f05050,0xffff000055550000,0x5f5f5f5f00000000,0xffff0f0f00000000],[0x55550000,0x555500000000,0xa0a0a0a0f0f0f0f0,0x50f050f050f050f0,0xa0a0a0a0a0a0a0a,0xbbaa3300bbaa3300,0x555055505550,0xaa88aa8800000000,0x5555aaaaaaaaaaaa,0x5555000000110000,0x5577000000330000,0x5544ffff00000000,0x5544000055445544,0x1111ffff00000000,0x5555505050505050,0x5050f0f0f0f0],[0xffccffcc0000ffcc,0x505050505050,0x5555ffff5500ff00,0xffff0000ff000000,0xffff0c0c0e0e0c0c,0xaa88ffccffcc,0xaabb5544aabb5544,0xaabbaabb55445544,0xffccaa88ffccffcc,0xfffffafafafafafa,0xfafa0000fafa0000,0xfff00000fff00000,0x5454545454545454,0xeeeecccccccccccc,0xccccccccffffcccc,0xffeeffcc],[0xffffaa88aa88aa88,0xffee0000aaaa0000,0xbbbb3333aaaa0000,0xffeeffeeaaaaaaaa,0xffff000055440000,0xaaaa0000aaff0000,0xeeeeeeee00000000,0xffffaaaa,0xbbbb0000aaaa0000,0xf0fffff00000000,0x5555555555550000,0xf0f0000000000000,0xfafafafaaaaaaaaa,0x2222000022220000,0x8888aaaa8888aaaa,0xccff0000ccff0000],[0xffccffeeffcc,0x5544aaaa5544aaaa,0xeeee0e0e0e0e0e0e,0xaa880000ffcc0000,0xeeee0e0eeeee0e0e,0xffffffff0000ffcc,0x1100330011003300,0xffffffffeeeecccc,0xfafaf0f0fafaf0f0,0x3322330033223300,0x5555555550505050,0xeeeeeeee,0xffffa0a0a0a0a0a0,0xff55ffffff00ff00,0xfff0fff0fff0,0x5555000055000000],[0xaaaaffff00000000,0xff00ff00aa00aa,0xffff0000aaaaaaaa,0xc0c0c0c0e0e0e0e0,0xf0c0f0c0f0c0f0c0,0xffff00000f0f0000,0xf5f5f5f5f0f0f0f0,0xfffff0f0fffff0f0,0xcc00ff00cc00ff00,0xc0c0c0c0c0c0c0c0,0xffccff00ffccff00,0xffffccccffffcccc,0xffffff00ffffff00,0xeeee4444eeee4444,0xffffaaaa00330022,0xaabbffffaaaaaaaa],[0xffee0000ffee0000,0x3333333311003300,0xa0a05050f0f05050,0xf5f5fafaf0f0fafa,0xf0f0c0c0e0e0c0c,0x55445544ffff5544,0x5544ffff55445544,0x30f0f0f0f0f0f0,0xaa88aa88aa88,0xffff0000ffffffcc,0xaa88aa88ffccaa88,0xeeffeeffcccccccc,0x5050f0f0f0f0f0f0,0xffffffffeeeeeeee,0xecececececececec,0xdcdcdcdcdcdcdcdc],[0xaaffaaaaaaffaaaa,0xaaaafafafafafafa,0x5555550055005500,0xfcfcccccfcfccccc,0xfcfcfcfccccccccc,0xccccccccfcfcfcfc,0xaaaaaaaa88888888,0xffffffffa0a0a0a0,0xfffffffff0f00000,0xafafafaf00000000,0xff000000000000,0xafafafafaaaaaaaa,0x5050505000000000,0x88888888aaaaaaaa,0xaaaaaaaa0a0a0a0a,0xcceecceecceeccee],[0x3300ff003300ff00,0xcc00cc00cc00cc00,0xcc00cc00cc00cc,0xfcfcf0f0fcfcf0f0,0xffee5544aaaa0000,0xaaaa0000ffee5544,0xaaaaffccffee,0xffffeeffeeeeeeee,0xffff5544ffee5544,0xaabb000000000000,0xffff554400000000,0x5544f5f45544f5f4,0x5544050455440504,0xe0eeeee0e0eeeee,0xaaaa5555ffff0000,0xffffaa88ffffffcc],[0xaaaa002200220022,0xaaaaaaaa00220022,0x1111333300000000,0xaaff00ffaaaa0000,0xbbbbaaaaaaaaaaaa,0x33003300bbaabbaa,0x5555f5f50000f0f0,0xccccfcfcfcfcfcfc,0xeeeeaaaaffffaaaa,0xdddddddd00000000,0x5f5f00005f5f0000,0xfff0fff000000000,0xfff0fff0,0xffffffff0000aaaa,0xff000000ffff0000,0xf0f0000ffff0000],[0xffffffff0000f0f0,0x1133000011330000,0x33ff000033ff0000,0xff330000ff330000,0x3300000033000000,0xccffccccccffcccc,0x5140514051405140,0xf1e00000f1e00000,0xffeeaa88aaaaaa88,0xffff0033aaaa0000,0xaabb00335544ffcc,0xaaaaffccffeeffcc,0xffff0033aaaa0022,0xaabb0000aaaa0000,0xffff0c0c0e0e0e0e,0xffff111100000000],[0xffeeaaaa00000000,0xffcc00000000,0xf3f35151f0f05050,0xeeffcccceeffcccc,0xffffaaaaaaaa0000,0x55445544aaaaaaaa,0x5555000055555544,0xaa880000ffcc,0xffffaaaaffffffee,0xaaaa0000ffee,0xfafbfafbf0f0f0f0,0xf0c0f0f0f0f0,0xffff222222222222,0x5f5f000000000000,0xfffff0f0fafaf0f0,0xf0f05050f0f0],[0xffff00aa00aa00aa,0xffffaaaacccc8888,0x3333222222222222,0xaaff0000aaaa0000,0xcccceeeecccceeee,0xf0f0fafaf0f0fafa,0xdddd0000cccc0000,0xaaaaaaaaffff0000,0xf0f0c0c0f0f0c0c0,0xf0f0c0c0f0f0c0c,0xbbbbaaaabbbbaaaa,0xafafaaaaafafaaaa,0xaaffaaaaaaaaaaaa,0x3300330011001100,0x3300330033223322,0x55005500000000],[0xaaa0aaa0fff0fff0,0xccccfcfcccccfcfc,0x55445544f5f4f5f4,0x5544554405040504,0x5544554455440000,0xaabbaabbaabb0000,0x5544554400005544,0xffff0000cccc,0xfafafafa00000000,0xffffffff50505050,0xf0f000000000000,0xf0f0f0f0a0a0a0a,0xf0f0f0f050505050,0xff00ff0055005500,0xfcfc0000fcfc0000,0xa0a0a0aaaaaaaaa],[0xf0f00000ffff0000,0xf0f0f0f0c0c0c0c0,0xaa80aa80aa80aa80,0x4c4c4c4c4c4c4c4c,0x88aa88aa88aa88aa,0xaa00aaaaaa00aaaa,0xcc000000cc0000,0x5544aa880000aa88,0xe0eaeae0e0eaeae,0x11ffff00000000,0xaabbaabbaaaaaaaa,0xfafbf0f3f0f0f0f0,0xaa88aaaaaaaa,0xaaaa5544aaaa5544,0xffffeeffcccccccc,0xe0f0c0c0e0f0c0c],[0xffffaa88aaaaaa88,0xa0a0f0e0f0e0f0e0,0xf0f05040f0f05040,0xffffe0e0e0e0e0e0,0xffccffccaa880000,0xaa885544ffcc,0xffeeffccaaaa0000,0xffffffff55440000,0xffff5555eeee4444,0x5555ffff5050f0f0,0x5555f0f05050f0f0,0xaaaa5555aaaa,0xffcc0000aa880000,0x55550000aaaa0000,0xaaaa000055550000,0xf0f0c0c0e0e0c0c0],[0x22aaaaaaaaaaaa,0xffcccccccccccccc,0xfffff0f3f0f0f0f0,0xaaaaaa88aaaa,0x555555550000,0x5f4c5f4c5f4c5f4c,0xeeee0000ffff0000,0x5040504050405040,0xa0b0a0b0a0b0a0b0,0xffcc0f0cffcc0f0c,0xfafafafafafa,0xffff0a0a0a0a0a0a,0xffaaffaaffaa,0xf0f0f0ff0f0f0f0,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0a0a0a0a],[0xffffffaaffaaffaa,0xffff5555cccc4444,0xf3f3f0f0f0f0f0f0,0xf0fff0f0f0f0f0f0,0x55440000ffcc0000,0xaabb000000330000,0xfafaaaaaaaaaaaaa,0xafafaaaaaaaaaaaa,0xfffffffff0c0f0c0,0xf3f0f3f00000000,0x5555050500000000,0xf5f55555f0f00000,0xffffffffaa88aa88,0xffccffcc0f0c0f0c,0xffccffccffcc0000,0xf5f5555500000000],[0x5555f5f500000000,0x5555555500005050,0xaaaa2222aaaa,0x2222aaaa0000aaaa,0xffaaff00ff00ff00,0xccffcccccccccccc,0x1111000011110000,0xffaaffaa00000000,0x3322332233223322,0xaaaa0000,0xffffffff55550000,0xffaaffaaff00ff00,0xf0f0f0f0a0a0a0a0,0xf0f0f0f0fafafafa,0xcccccccc44444444,0x505050500000000],[0xffff3333ffff0000,0xff00ff00ffffff00,0xeecc0000eecc0000,0x88ff000088ff0000,0x7700000077000000,0xff77ff00ff77ff00,0x77000000770000,0x8800ff008800ff00,0x88ff888888ff8888,0xddff0000ddff0000,0xddffccccddffcccc,0xbb33aa00bb33aa00,0x33f300f033f300f0,0x7700770077007700,0x2200220022002200,0xaa000000aa000000],[0xf000f000f000f00,0x30f000f030f000f0,0xcc000000cc000000,0xf3c0f1e0f3c0,0xaabb557755445544,0xffffaeae0e0eaeae,0xffce0e0e0e0e0e0e,0xffffaeae0e0e0e0e,0x5f5f0e0e0e0e0e0e,0xaebfaebf0e0e0e0e,0xaabbffccaabbffcc,0xffff0e3f0e0e0e0e,0xffffaeaeaeaeaeae,0xffccddccffcc,0xaabbffffaaaa0000,0x5544ffcc0000aa88],[0xaa885544ffcc5544,0x5040f0c0f0f0f0f0,0xffffeecceecceecc,0xffff003355440000,0xffeeeeeeeeeeeeee,0x5555aaaa0011aaaa,0xffffeeeeeeffeeee,0xddddeeeecccceeee,0xffcceecceecceecc,0xaaaa5550fffa5550,0xaaaa5050fafa5050,0x5555fafa5050fafa,0xffff4444eeee4444,0x55554444eeeeeeee,0x5577aa880033ffcc,0xaabbffff55445544],[0x5555aaaa0011ffee,0xaaaa556655665566,0xddddeeeeeeeeeeee,0x5555eeeeeeeeeeee,0x2222332233223322,0xffcc554400000000,0xeeee4444eeee,0x5f5f4c4c4c4c4c4c,0xddccffcc00000000,0xaa880000ffcc5544,0xffffffffaabb0000,0xfff0aaa0aaa0aaa0,0x5555aaaa5500aaaa,0xccffcceecceeccee,0xffccffccaa88ffcc,0xaa88aa8855445544],[0x55550000aaaaaaaa,0xffff5544aaaa0000,0x55440000ffeeaaaa,0xffcc5544ffcc0000,0xffff557700000000,0xa0a0f0e0f0e0f0e,0xaaaaffeeaaaaaaaa,0xaaaa0022aaaaaaaa,0xffffaaaa0a0aaaaa,0xfffcf0f0f0f0f0f0,0xaaaa0000aaaaaa88,0xffffccccccffcccc,0xffff0000aaaf0000,0xaaaa5555aaff5500,0xcccc8888ffffaaaa,0xffffddddcccccccc],[0xe0e0e0eeeeeeeee,0xeeeeeeee0e0e0e0e,0xeeee0000eeeeeeee,0xffeeff00ffeeff00,0x1100ff001100ff00,0xfafa5050fafa5050,0xf0f00000a0a00000,0xffff0a0aaaaa0a0a,0xf0f00000a0a0000,0x3333333322220000,0xf5f50000f0f00000,0xffffaaaaff00aa00,0x5577ffff00000000,0x5550fff05550fff0,0xffffaaaaffaaaaaa,0xff00aa00aa00aa],[0xfff05550fff05550,0xfff0000000000000,0xffff0000000f0000,0xffff5555f0f05050,0xfffffafaf0f0fafa,0x55440000ffccffcc,0x55555555cccccccc,0x55555555ff00ff00,0xddddddddeeeeeeee,0xff55ff55ffaaffaa,0xfafaaaaaf0f00000,0xbbbbaaaa00000000,0xfff05550fff0,0xaaffaaaa00000000,0xffcc000055440000,0xf1f1f1f1f0f0f0f0],[0xe0e0e0e0f0f0f0f0,0xdcdcdcdccccccccc,0xececececfcfcfcfc,0x3311331133003300,0x5555001100000000,0xfcfcfcfcfcfc,0xffffffff00005544,0xffff0000ffff5544,0xf5c45544f5c45544,0x5544f5c45544f5c4,0x55445544f5c4f5c4,0xaabbaaaaffffaaaa,0x554455445544ffcc,0x55445544ffcc5544,0xaaaaaaaaffeeaaaa,0x5555555500005544],[0xcccceeeeeeeeeeee,0xfcfccccccccccccc,0xaaaaffffaaaaeeee,0xaaaa0000aaaa2222,0xffff5555ffff4444,0x555500004444,0xaaaa2222aaaa0000,0xaaaaaaaafffafffa,0x5555f5f55500f5f0,0xffff5555ffff5500,0x555500005500,0x5555f0f0f0f0f0f0,0xaaaaf0f0f0f0f0f0,0xc0c0f0f0f0f0f0f0,0xaaaaa0a0a0a0a0a0,0xaaaa0a0a0a0a0a0a],[0xff00fff0fff0fff0,0xf000f0f0f0f0f0f0,0xaaaa0a0aaaaa,0xc0c0c0c0f0f0c0c0,0xc0c0c0c0f0f0c0c,0xa0a0a0a0f0f0a0a0,0xfafafafafffffafa,0xa0a0a0a0f0f0a0a,0x5050505000005050,0xffffcccc00000000,0x5f5f5f5f0a0a0a0a,0xf5f5f5f5a0a0a0a0,0xfafafafa,0xf5f50000f5f50000,0xffffffff0a0a0a0a,0xaf8caf8caf8caf8c],[0xaaaaaaaaaa00aa00,0xffff505050505050,0xffaaffaa,0xeeeecccc00000000,0xaa880000aa880000,0x3333222233332222,0x5555000050500000,0x55555555f0f0f0f0,0xaaaaaaaaf0f0f0f0,0xffffff00ffaaff00,0xcccc0000eeee0000,0xeeeeccccffffcccc,0xaaaa8888ffffcccc,0x5550555000000000,0xaaa0aaa0aaa0aaa0,0xaaaaa0a0fffff0f0],[0xffff0000f0f0,0xa0a0a0a0aaaaaaaa,0xaaaaaa00ffffff00,0x3333330033333300,0xaa00aa00aaaaaaaa,0x3333333333330000,0xccccffffcccccccc,0xf0cffcc0f0cffcc,0xf0c0f0cffccffcc,0x330000ffff0000,0xffcc0000,0x5555505055555050,0xfffff0f000000000,0xffff0000f0f0f0f0,0xffffaaaafafaaaaa,0xf0f0f0f0fffff0f0],[0xf0f0f0f00000f0f0,0xffffffff22222222,0xee4cee4cee4cee4c,0xeecccccceecccccc,0xeac0eac0eac0eac0,0xeecceeeeeecceeee,0xffa0ffa0ffa0ffa0,0x2a2a2a2a2a2a2a2a,0xffc0ffc0ffc0ffc0,0xc0f0c0f0c0f0c0f0,0xc0c0f0f0c0c0f0f0,0xaa0aaa0aaa0aaa0a,0xcc0ccc0ccc0ccc0c,0xccc0ccc0ccc0ccc,0xafaaafaaafaaafaa,0xc0c0c0c0c0c0c0c],[0xf000f000f000f000,0x70f000f070f000f0,0xd0f0c0c0d0f0c0c0,0xd0f0d0f0d0f0d0f0,0x1030103010301030,0x50f0000050f00000,0x50f0f0f050f0f0f0,0x7755000077550000,0x30f030f030f030f0,0xf8f8f8f8f8f8f8f8,0xcccccc00cccccc,0xcc00cccccc00cccc,0xff000000ff00,0xaebf0e3f0e0e0e0e,0xa0a0f1e0f1e0f1e0,0xaebf0c3f0e0e0c0c],[0x5555eeee4455eeee,0xf1c0f1c0f1c0,0x5140f3c05140f3c0,0xddccaa888888aa88,0xf3f3f3f3f1f0f3f0,0xaaaa5050f0f05050,0x55775577aaaaaaaa,0x5577446644664466,0xffff0033aabb0000,0xf3f3f1f0f1f0f1f0,0xf0e0e0e0e0e0e0e,0xf0f0e0e0e0f0e0e,0x3333333311001100,0x22eeeeeeeeeeee,0xeeeeeecceeee,0xfafa5a5afafa],[0x5f5f50505a5a5050,0xa0afafa5a5afafa,0x88880000ddccffcc,0x2233ffff00000000,0xffcc5544aa880000,0xffff0033ffff0000,0xffffffcc5544ffcc,0x5544ffccffffffcc,0xaaaa5544ffee,0x5555aaaa4444aaaa,0x5555ffaa5500ffaa,0xffffaaaa55440000,0xf5f55050f0f05050,0xf3f35050f0f05050,0xffffaaaa0033aaaa,0x5550fff05550],[0x55445544aa88aa88,0x5577000000220000,0xf3c0f3c0f1e0f1e0,0xffff5555aabb0000,0xaaaaaaaa55445544,0x5577002200220022,0xffffaabb55440000,0xffff5544aabb0000,0xaabbffffaabb0000,0xffff55445544,0x3333110011001100,0x5555445544444444,0xaaaa5555bbbb4444,0xf0f5a5a5a5a5a5a,0x55555050f0f05050,0x5a5a5a5a0f0f5a5a],[0x5555ffff4444eeee,0xbbbb1111aaaa0000,0x1111bbbb0000aaaa,0x1111ffff0000aaaa,0xffff5555eeee0000,0x55555555eeeeeeee,0x1100ffcc1100ffcc,0xffccffcc11001100,0xe2e0e2e0e2e0e2e,0x1111f1f10000f0f0,0xeeeee0e0e0e0e0e0,0xffff2222aaaa2222,0xffffa0a0aaaaa0a0,0xb3b3a0a0a0a0a0a0,0xffffa0a0ececa0a0,0xfafa5050fafa],[0xffff5050fafa5050,0xffaa5500ffaa,0x55555555ffaaffaa,0xffff00aaaaaa00aa,0xddcc0000ddcc0000,0xddccffcc,0xffccffcc5544ffcc,0xaaa00000fff0fff0,0xff55ffffff00ffaa,0xffffddddeeeecccc,0xffffff55ffaaff00,0xaaaa000000220000,0xaaaa0000fffafff0,0xffffaaaa000f000a,0x5550fff0fff0,0xf3f37373f0f05050],[0xaaa0fff0fff0,0xffffaaaaccccaaaa,0xaaaafff0fffa,0x5050f0f05050,0x3333aaaa0000aaaa,0xf0faaaa0000aaaa,0xffaaaa0000aaaa,0xaaa0fff0fff0fff0,0x5577003300000000,0x55550000ffddffcc,0x1111111122222222,0x55005500aa00aa,0xaaaaaaaaffccffcc,0x51515151f0f0f0f0,0xeaeaeaeaf0f0f0f0,0xeeeeaaaaffff0000],[0x55555050f0f0f0f0,0xaaaafafaf0f0f0f0,0x11111111aaaaaaaa,0x550055aaaaaaaa,0xdddd0d0dcccc0c0c,0xa5a5a5a5f0f0f0f0,0x3300331133003300,0x3300775533003300,0xe0e0c0c0f0f0c0c0,0xe0e0c0c0f0f0c0c,0x5550fff00000fff0,0xaaaaffffffff0000,0xffdd5555ffcc0000,0x5555ffdd0000ffcc,0x55555555ffccffcc,0xaaa00000fff00000],[0x5577000000000000,0xffff0000aa880000,0xaa880000ffff0000,0xaa88aa88ffffaa88,0x5555555550405040,0xffff0000f0c00000,0xffdd555500000000,0x5555555555440000,0x5555ffdd00000000,0x55550000ffdd0000,0xbbaa330033003300,0xf0f05050f0f04040,0x5555f5f54444f4f4,0x5555050544440404,0xf5f55555c4c44444,0x5555f5f54444c4c4],[0x5555ffffcccccccc,0xbbbb0000aaaaaaaa,0x1111515100005050,0x5550555000005550,0xfffaaaaaaaaaaaaa,0xfffa0000aaaa0000,0xaaafaaaaffffaaaa,0xaaaa0000fffa0000,0xffffaaaaaaafaaaa,0xaaaafffafffafffa,0xaaa0aaa0fff0aaa0,0xf5f55555f5005500,0xf0faaaa0a0aaaaa,0x5555050555000500,0x5555f5f55500f500,0xaaff0a0faaaa0a0a],[0x5555f0f00000f0f0,0xeeeeccccececcccc,0xffaaff00ffa0ff00,0xaaffaaaa0a0f0a0a,0x5555ffffff00ff00,0xaaff0000aaaaaaaa,0xffeeffccffccffcc,0x1100330033003300,0x3322330033003300,0xffff0000fafa0000,0xffff0000afaf0000,0xffff0000ffaa0000,0xf0ff0f0f0f0f0f0,0x5500555055505550,0xaaaaffffffffaaaa,0xe0e0e0e0f0f0e0e0],[0xe0e0e0e0f0f0e0e,0xeeee000000000000,0xffffffffeeee0000,0xeeeeffff00000000,0x11110000ffff0000,0xffff000011110000,0xeeeeeeeeeeee0000,0xeeeeeeee0000eeee,0xddddffff00000000,0xdddd000000000000,0xffff000022220000,0x22220000ffff0000,0x7777777722222222,0xf2f22222f2f22222,0xf2f2f2f222222222,0x22222222f2f2f2f2],[0x22222222ffff2222,0xa0a00000ffff0000,0x5a5a5a5a5a5a5a5a,0x5f5f5f5f4c4c4c4c,0xb3b3b3b3a0a0a0a0,0x5f5f5f5f5f005f00,0xa0ffa0ffa0a0a0a0,0xa0a0a0a0ffffa0a0,0x50505050fafafafa,0xfafafafa50505050,0xfafa000000000000,0x505ffff00000000,0x5050000ffff0000,0xffff000005050000,0xfafafafafafa0000,0xfafafafa0000fafa],[0xfafa0000fafafafa,0xf5f5000000000000,0xffff00000a0a0000,0xa0a0000ffff0000,0xa0a0a0affff0a0a,0xafaf000000000000,0xffff000050500000,0x50500000ffff0000,0xafafafaf8c8c8c8c,0x7373737350505050,0xafafafafaf00af00,0x50ff50ff50505050,0x50505050ffff5050,0xf0affaa0f0affaa,0xffaa0f0affaa0f0a,0xf0a0f0affaaffaa],[0xffaaffaa0f0a0f0a,0xffaa000000000000,0x55ffff00000000,0x550000ffff0000,0xffff000000550000,0xffaaffaaffaa0000,0xffaaffaa0000ffaa,0xffaa0000ffaaffaa,0xff55000000000000,0xffff000000aa0000,0xaa0000ffff0000,0x55ff55ff00aa00aa,0xf0fa00aaf0fa00aa,0xf0faf0fa00aa00aa,0xaa00aaf0faf0fa,0xaa00aaffff00aa],[0xeeeecccc,0xcccccccceeeecccc,0xf5f5fffff0f0f0f0,0xa0a00000f0f0f0f0,0xaaaa000088880000,0xfafaf0f0aaaa0000,0xaaaa0000fafaf0f0,0xafaf0f0faaaa0000,0xfff0aaa0fff0aaa0,0xffffaaaaf0f0a0a0,0xf0f0a0a0ffffaaaa,0xff00aa00ffffaaaa,0xffffffaaff00ff00,0xfffff5f5f0f0f0f0,0xffffff55ff00ff00,0x3333bbbb0000aaaa],[0xf0fafaf0000aaaa,0xffff5555ff005500,0xffaaff0000aaaa,0xddddcccc00000000,0xf1f1f0f0f1f1f0f0,0xe0e0f0f0e0e0f0f0,0xff55ff00ff00ff00,0xccccccccddddcccc,0xaa88ffccaa88ffcc,0xaaaaffff8888cccc,0x4444000055550000,0x5550000055500000,0x505000055550000,0x5555000005050000,0x5050000055550000,0x5500000055550000],[0xeeee0000cccc0000,0x55505550fff0fff0,0xffffccccaaaa8888,0xcccc0000dddd0000,0xfff0fff0aaa0aaa0,0xf0fffff0a0aaaaa,0xfffff0f0aaaaa0a0,0xffff0f0faaaa0a0a,0xf0f0f0faaaaaaaa,0xf0f0f0f0aaaaaaaa,0xffffff00aaaaaa00,0x3333000022220000,0xff000000aa0000,0xffccffccddccddcc,0xaa88aa88,0xfff0fff055505550],[0xf0f00000fafaaaaa,0x2222000033330000,0xafaf0000ffff0000,0xfafa0000ffff0000,0x5f5f00000f0f0000,0xff550000ff000000,0xccddccddcccccccc,0xffaa0000ffff0000,0x3333111133330000,0xccccddddcccccccc,0xff00ff55ff00ff00,0xfafaf0f0fffff0f0,0x5050f0f00000f0f0,0xffaaff00ffffff00,0xa8a8a8a8fcfcfcfc,0x5555444400000000],[0x7777555533330000,0xaaaaaaaacccccccc,0x505555500000000,0x5555505000000000,0x5f5f55550f0f0000,0x5555550000000000,0x55ff555500ff0000,0xaaaaaaaaff00ff00,0x5757575700000000,0xabab0000abab0000,0xabababab00000000,0xfefeaaaafefeaaaa,0x303ffff00000000,0xfefefefeaaaaaaaa,0x3030000ffff0000,0xaaaaaaaafefefefe],[0xffff000003030000,0x5577000055770000,0xfaeafaeafaeafaea,0xa2a0a2a0a2a0a2a,0xf3f00000f3f0000,0x22aaaa0022aaaa,0xffffffffffcc0000,0xaaaaffeeaaaaffee,0xaaaa0022aaaa0022,0x220022aaaaaaaa,0x5555777700000000,0xffffeeeeaaaaaaaa,0xaaaaaaaaffffeeee,0x7777555500000000,0x5555555511110000,0xaaaaaaaabbbbaaaa],[0xeeeeffffaaaaaaaa,0x5555000077770000,0x5050505040404040,0xa0a0a0a0b0b0b0b0,0xf0fffff0c0ccccc,0xffff0f0fcccc0c0c,0xf0f03030f0f0,0xbbbb0000aaaa,0x7777000055550000,0x5555111155550000,0xf3f33333f0f00000,0x3333f3f30000f0f0,0x555f555f00000000,0xaaaf0000aaaf0000,0x55505550,0xaaafaaaf00000000],[0xfffaaaaafffaaaaa,0xfffff00000000,0xfffafffaaaaaaaaa,0xf0000ffff0000,0xfff0fff0fff00000,0xfff0fff00000fff0,0xfff00000fff0fff0,0xfafaaaaa00000000,0x5555555550500000,0xafafffffaaaaaaaa,0xf0fffff0f00ff00,0xf0ff00fff0f00000,0x55555f5f00000000,0xfffffafaaaaaaaaa,0xaaaaaaaafffffafa,0xffffafafaaaaaaaa],[0xffff0f0fff000f00,0xfff0ff0000f0f0,0xfffff0f00000f0f0,0xafafaaaa00000000,0x5f5f555500000000,0x5555555505050000,0xfafaffffaaaaaaaa,0xfafa0000aaaa0000,0xf0f0f0f0ffff0000,0xaaaa0000afaf0000,0xaaaa0000a0a00000,0xffaaffaafffafffa,0xaaaa0000fafa0000,0xafaf0000aaaa0000,0xfafaaaaaffffaaaa,0xeeeeeecceeeeeecc],[0x555555ff00000000,0xffffffaaaaaaaaaa,0xaaaaaaaaffffffaa,0x55ff555500000000,0x5555555500550000,0xffaaffffaaaaaaaa,0x5050505050005000,0xa0a0a0a0a0f0a0f0,0xaaff0000aaaa,0xeecceecceeeeeeee,0xffaaaaaaffffaaaa,0xfafaf0f0f0f0f0f0,0x3333330033003300,0xeeeeeeeeffffeeee,0x2222222233332222,0xffaaffaaffffffaa],[0xaa00aa00ff00aa,0xfafafafaf0f0fafa,0x50505050f0f05050,0x4444444455554444,0xeeeecccceeeeeeee,0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0x2222222200000000,0x22222222,0xf5f5f5f500000000,0xff550000ff550000,0xffffffff00aa00aa,0xff55ff5500000000,0xddddccccddddcccc,0x5050000050500000,0x505000005050000],[0x55000000550000,0xa8a8a8a8a8a8a8a8,0xfcfcfcfc00000000,0xfcfcfcfc,0xaaaa8888aaaa8888,0x5555444455554444,0xffffcccc,0xffffffff33330000,0x33330000,0xccccffff00000000,0xaaaaa0a0aaaaa0a0,0xfffff0f0,0xa0a0aaaaa0a0aaaa,0xffffffff0f0f0000,0xf0f0ffff00000000,0xaaaaaaaaa0a0a0a0],[0xaaaaaa00aaaaaa00,0x5555550055555500,0xffffff0000000000,0xffffff00,0xffffffff00ff0000,0xff00ffff00000000]]
def g_in2:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc]
def g_in3:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0]
def g_in4:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00]
def g_in5:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000]
def g_in6:List Nat:=[0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

def s0_T:Nat:=0x6666666666666666
def s0_R:List Nat:=[0,1]
def s0_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2)]
theorem s0_B:baseOK s0_T s0_R s0_E=true:=by decide+kernel
def s0_Z:List SliceD:=[]
theorem s0_Z_ok:∀ s ∈ s0_Z,SliceProp true s0_R s0_T s:=fun _ h=>by cases h
def s0_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
def s0_K16:=toC16 (s0_t.kws.map mkKwM)
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 11
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [3]
set_option maxHeartbeats 0 in
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 3 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0xbebebebebebebebe
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,16,32,0x80]
def s1_QM:List Nat:=[1,64]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 3 6 2 4 0x555 0xfff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 4 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0x2828282828282828
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
theorem s2_s_0:SliceProp true s2_R s2_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s2_B s0_B s0_L (by decide+kernel)
def s2_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=by
 intro s hs;simp only [s2_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s2_s_0
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[3,5],[0,1,2,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide+kernel)) (by decide+kernel)
def s2_PM:List Nat:=[8,32]
def s2_QM:List Nat:=[1,2,4,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 1 1 63 2 6 64 65 0xfff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_3:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_3:LevelN true s2_T 3 s2_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 4 [0]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T:Nat:=0x2c2c2c2c2c2c2c2c
def s3_R:List Nat:=[0,1,2]
def s3_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s3_B s0_B s0_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s3_s_0
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5],[0,1,4,6,7])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[4,8,32]
def s3_QM:List Nat:=[1,2,16,64,0x80]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 1 1 31 3 5 32 0x421 0x7fff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s3s:=Packed.states g_in3 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_3:=s3s 1 [7]
set_option maxHeartbeats 0 in
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 4 := lowSearch s3_B s3_l_3 (by decide +kernel)

def s4_T:Nat:=0x2e2e2e2e2e2e2e2e
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
def s4_Z:List SliceD:=[]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=fun _ h=>by cases h
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide)) (by decide+kernel)
def s4_PM:List Nat:=[2,4,8,32]
def s4_QM:List Nat:=[1,16,64,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 0 0 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_2:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_2:LevelN true s4_T 2 s4_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 3 [0]) s4_cfg (LevelN_nil true s4_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 3 := lowSearch s4_B s4_l_2 (by decide +kernel)

def s5_T:Nat:=0xacacacacacacacac
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
def s5_Z:List SliceD:=[]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=fun _ h=>by cases h
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide)) (by decide+kernel)
def s5_PM:List Nat:=[4,8,32,0x80]
def s5_QM:List Nat:=[1,2,16,64]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 0 0 15 4 4 16 0x1111 0xffff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_2:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_2:LevelN true s5_T 2 s5_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 3 [0]) s5_cfg (LevelN_nil true s5_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 3 := lowSearch s5_B s5_l_2 (by decide +kernel)

def s6_T:Nat:=0x9bf89bf89bf89bf8
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x2222222222222222,3,[2,3],false):=mkSlice (w:=1) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s6_B s0_B s0_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0x5555555555555555,3,[2,3,1],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s6_B s2_B s2_L (by decide+kernel)
theorem s6_s_4:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f,3,[0,3,1],false):=mkSlice (w:=0) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_5:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[2,1,0],true):=mkSlice (w:=8) s6_B s3_B s3_L (by decide+kernel)
theorem s6_s_6:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s6_B s1_B s1_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x2222222222222222,3,[2,3],false),(0xf000f000f000f000,3,[0,1],true),(0x5555555555555555,3,[2,3,1],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xf0f0f0f0f0f0f0f,3,[0,3,1],false),(0xff00ff00ff00ff00,4,[2,1,0],true),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
 · exact s6_s_4
 · exact s6_s_5
 · exact s6_s_6
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[3,4,5,6,7,8,9,11,12,15],[0,1,2,10,13,14])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[8,16,32,64,0x80,0x100,0x200,0x800,0x1000,0x8000]
def s6_QM:List Nat:=[1,2,4,0x400,0x2000,0x4000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 7 7 63 10 6 64 0x41041041041041 0xfffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65540,4) else (65538,4)) else (65539,3)) else (65537,2)) else (0,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 4 [0x80f8788f8778ff01f]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 3 10 [0x1fee]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
def s6_x_5:=toC256 s6_d_5
set_option maxHeartbeats 0 in
theorem s6_n_5:4=s6_d_5.length:=rfl
def s6_d_6:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_6:LevelN true s6_T 6 s6_d_6:=levelStep_fast (nl:=4) (nx:=s6_x_5) (s6h 10 10 [0x4591]) s6_cfg s6_l_5 s6_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 7 := lowSearch s6_B s6_l_6 (by decide +kernel)

def s7_T:Nat:=0x9a9a9a9a9a9a9a9a
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,7],[0,2,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,8,16,0x80]
def s7_QM:List Nat:=[1,4,32,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 15 4 4 16 0x1111 0xffff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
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
theorem s8_s_0:SliceProp true s8_R s8_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s8_B s0_B s0_L (by decide+kernel)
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

def s9_T:Nat:=0xadf8adf8adf8adf8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,0,8)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s9_B s0_B s0_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s9_B s7_B s7_L (by decide+kernel)
theorem s9_s_2:SliceProp true s9_R s9_T (0xff00ff00ff00ff00,4,[2,1,0],true):=mkSlice (w:=8) s9_B s8_B s8_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xff00ff00ff00ff00,4,[2,1,0],true)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
 · exact s9_s_2
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,6,7,8,10,11,13,15],[0,1,2,9,12,14])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,16,32,64,0x80,0x100,0x400,0x800,0x2000,0x8000]
def s9_QM:List Nat:=[1,2,4,0x200,0x1000,0x4000]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (65541,1))
def s9s:=Packed.states g_in4 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_5:=s9s 1 [15]
set_option maxHeartbeats 0 in
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s9h 2 6 [0x10a]) s9_cfg (LevelN_nil true s9_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T:Nat:=0x6a6a6a6a6a6a6a6a
def s10_R:List Nat:=[0,1,2]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s10_B s0_B s0_L (by decide+kernel)
def s10_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,32,64]
def s10_QM:List Nat:=[1,4,16,0x80]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 1 15 4 4 16 0x1111 0xffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in3 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [7]
set_option maxHeartbeats 0 in
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 4 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T:Nat:=0x87aa87aa87aa87aa
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true):=mkSlice (w:=1) s11_B s2_B s2_L (by decide+kernel)
theorem s11_s_1:SliceProp true s11_R s11_T (0xff00ff00ff00ff00,4,[2,0,1],true):=mkSlice (w:=8) s11_B s10_B s10_L (by decide+kernel)
theorem s11_s_2:SliceProp true s11_R s11_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s11_B s7_B s7_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true),(0xff00ff00ff00ff00,4,[2,0,1],true),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s11_s_0
 · exact s11_s_1
 · exact s11_s_2
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[1,3,5,7,8,9,10,15],[0,2,4,6,11,12,13,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x8000]
def s11_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (1,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_5:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_5:LevelN true s11_T 5 s11_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s11h 2 6 [0]) s11_cfg (LevelN_nil true s11_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 6 := lowSearch s11_B s11_l_5 (by decide +kernel)

def s12_T:Nat:=0x1af01af01af01af0
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,8,9),(1,12,14),(2,0,4),(3,1,9)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
theorem s12_s_0:SliceProp true s12_R s12_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s12_B s8_B s8_L (by decide+kernel)
theorem s12_s_1:SliceProp true s12_R s12_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s12_B s0_B s0_L (by decide+kernel)
theorem s12_s_2:SliceProp true s12_R s12_T (0x3333333333333333,4,[2,0,3],false):=mkSlice (w:=0) s12_B s10_B s10_L (by decide+kernel)
theorem s12_s_3:SliceProp true s12_R s12_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s12_B s3_B s3_L (by decide+kernel)
def s12_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0x8888888888888888,3,[2,3],false),(0x3333333333333333,4,[2,0,3],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=by
 intro s hs;simp only [s12_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s12_s_0
 · exact s12_s_1
 · exact s12_s_2
 · exact s12_s_3
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[4,5,6,7,9,11,12],[0,1,2,3,8,10,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide+kernel)) (by decide+kernel)
def s12_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x1000]
def s12_QM:List Nat:=[1,2,4,8,0x100,0x400,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 4 4 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65539,2) else (0,2)) else (1,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_5:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_5:LevelN true s12_T 5 s12_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s12h 6 7 [0x1ad]) s12_cfg (LevelN_nil true s12_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 6 := lowSearch s12_B s12_l_5 (by decide +kernel)

def s13_T:Nat:=0x88f088f088f088f0
def s13_R:List Nat:=[0,1,2,3]
def s13_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s13_B s5_B s5_L (by decide+kernel)
def s13_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s13_s_0
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s13_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s13s:=Packed.states g_in4 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 1 [15]
set_option maxHeartbeats 0 in
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 4 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 4 := lowSearch s13_B s13_l_3 (by decide +kernel)

def s14_T:Nat:=0x6e6e6e6e6e6e6e6e
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s14_B s0_B s0_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s14_s_0
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[2,4,8,32,64]
def s14_QM:List Nat:=[1,16,0x80]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 1 1 7 5 3 8 0x1249 0x7fff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 1 [7]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 4 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 4 := lowSearch s14_B s14_l_3 (by decide +kernel)

def s15_T:Nat:=0x99b3ff8099b3ff80
def s15_R:List Nat:=[0,1,2,3,4]
def s15_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0000000f000000,3,[0,1],true):=mkSlice (w:=24) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0xa0a00000a0a0000,3,[1,3],true):=mkSlice (w:=17) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_4:SliceProp true s15_R s15_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s15_B s2_B s2_L (by decide+kernel)
theorem s15_s_5:SliceProp true s15_R s15_T (0x3030303030303030,4,[3,4,0],false):=mkSlice (w:=4) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_6:SliceProp true s15_R s15_T (0x202020202020202,3,[3,4],false):=mkSlice (w:=1) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_7:SliceProp true s15_R s15_T (0x505050505050505,3,[3,4,1],false):=mkSlice (w:=0) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_8:SliceProp true s15_R s15_T (0xaaaa0000aaaa0000,4,[3,2,1],true):=mkSlice (w:=17) s15_B s8_B s8_L (by decide+kernel)
theorem s15_s_9:SliceProp true s15_R s15_T (0xff00ff00ff00ff,4,[0,2,4,1],false):=mkSlice (w:=0) s15_B s13_B s13_L (by decide+kernel)
theorem s15_s_10:SliceProp true s15_R s15_T (0xaa00aa00aa00aa,3,[2,4,1],false):=mkSlice (w:=1) s15_B s5_B s5_L (by decide+kernel)
theorem s15_s_11:SliceProp true s15_R s15_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s15_B s9_B s9_L (by decide+kernel)
theorem s15_s_12:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,6,[3,0,1,4],false):=mkSlice (w:=0) s15_B s11_B s11_L (by decide+kernel)
theorem s15_s_13:SliceProp true s15_R s15_T (0x303030303030303,4,[3,4,0],false):=mkSlice (w:=0) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_14:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s15_B s6_B s6_L (by decide+kernel)
theorem s15_s_15:SliceProp true s15_R s15_T (0xffff0000ffff0000,6,[3,2,1,0],true):=mkSlice (w:=16) s15_B s12_B s12_L (by decide+kernel)
theorem s15_s_16:SliceProp true s15_R s15_T (0xa0a0a0a0a0a0a0a,4,[3,1,4],false):=mkSlice (w:=1) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_17:SliceProp true s15_R s15_T (0x5050505050505050,3,[3,4,1],false):=mkSlice (w:=4) s15_B s4_B s4_L (by decide+kernel)
theorem s15_s_18:SliceProp true s15_R s15_T (0xf000f000f000f0,3,[0,4,1],false):=mkSlice (w:=4) s15_B s5_B s5_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xf0000000f0000000,3,[0,1],true),(0xf0000000f000000,3,[0,1],true),(0xa0a00000a0a0000,3,[1,3],true),(0xf000f000f000f000,4,[4,0,1],true),(0x3030303030303030,4,[3,4,0],false),(0x202020202020202,3,[3,4],false),(0x505050505050505,3,[3,4,1],false),(0xaaaa0000aaaa0000,4,[3,2,1],true),(0xff00ff00ff00ff,4,[0,2,4,1],false),(0xaa00aa00aa00aa,3,[2,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,6,[3,0,1,4],false),(0x303030303030303,4,[3,4,0],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xffff0000ffff0000,6,[3,2,1,0],true),(0xa0a0a0a0a0a0a0a,4,[3,1,4],false),(0x5050505050505050,3,[3,4,1],false),(0xf000f000f000f0,3,[0,4,1],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
 · exact s15_s_4
 · exact s15_s_5
 · exact s15_s_6
 · exact s15_s_7
 · exact s15_s_8
 · exact s15_s_9
 · exact s15_s_10
 · exact s15_s_11
 · exact s15_s_12
 · exact s15_s_13
 · exact s15_s_14
 · exact s15_s_15
 · exact s15_s_16
 · exact s15_s_17
 · exact s15_s_18
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(14,[(3,1,2)]),(14,[(3,1,3)]),(14,[(0,0,2)]),(16,[]),(17,[]),(14,[(0,0,3)]),(18,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[7,8,9,10,11,12,13,14,15,16,17,20,21,23,24,27,28,31],[0,1,2,3,4,5,6,18,19,22,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x10000,0x20000,0x100000,0x200000,0x800000,0x1000000,0x8000000,0x10000000,0x80000000]
def s15_QM:List Nat:=[1,2,4,8,16,32,64,0x40000,0x80000,0x400000,0x2000000,0x4000000,0x20000000,0x40000000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 23 23 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (58,8) else (57,8)) else (65536,7)) else (bif bt v 6 then (18,7) else (16,7))) else (bif bt v 5 then (bif bt v 6 then (14,7) else (13,7)) else (bif bt v 6 then (6,7) else (4,7)))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (17,6)) else (bif bt v 5 then (15,6) else (11,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (9,6) else (5,6)) else (65544,5)) else (bif bt v 4 then (65539,5) else (65538,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (12,5) else (10,5)) else (65542,4)) else (bif bt v 3 then (65541,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (2,3) else (1,3)) else (0,2)))
def s15s:=Packed.states g_in5 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 5 [0x1693452d2b28779682c461731b02c4b0cb87ca1625c]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 1 26 [2]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
def s15_x_4:=toC256 s15_d_4
set_option maxHeartbeats 0 in
theorem s15_n_4:5=s15_d_4.length:=rfl
def s15_d_5:=s15s 36 [0x60b3368fee60b33e1f98fcfc47e19616398da163987ecf81de16398f816230a5e1690b12e1f789493c4a4fb49e7d62524f1293e92789485b93c32c4a49e7ce3f,0x7f23b3f9cc5b0cb231cc671ffcc4f3451d1a28ec7fc213cfdc7ead23b185cc4f3f51fab38fcb0c7e7ca3f169cc5d169dc5e1690efe07a0868e5a0ef3472d065e,0x15ac7e]
set_option maxHeartbeats 0 in
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nl:=5) (nx:=s15_x_4) (s15h 79 26 [0x1a8c2109034406240b0c9d10d294839c9a20484028420c1281914122c68bd21dad299e]) s15_cfg s15_l_4 s15_n_4 rfl (by decide+kernel)
def s15_x_5:=toC256 s15_d_5
set_option maxHeartbeats 0 in
theorem s15_n_5:36=s15_d_5.length:=rfl
abbrev s15L6:=LevelN true s15_T 6
theorem s15g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s15_T 5 23 23 36 0x3fff 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s15_PM s15_QM s15_C16 s15_K16 s15_t.perms s15_x_5 Wp hs=true):s15L6 Wp:=levelStep_fast (nl:=36) (nx:=s15_x_5) hs s15_cfg s15_l_5 s15_n_5 rfl h
def s15d6_0:=s15s 40 [0x3bcbfc3316f8102d84e05a0efe05a56d1d9a38ec2cc2dcbe1961665fcc1665d1fb1f9fe8fc2c42dcbe1961625f0b1cc5d081625e0ef0b12f0948bc4a47e7f63f,0xb1c5fb87db87e58a3f233cc59233cc5b1112332c919902dab88ed5bc7610817c9fc7e1de1aa5b0efcc5f2330ef2d8c28fc3bc614be7fe3f0ef1a72d8b48fc5a4,0]
set_option maxHeartbeats 0 in
theorem s15l6_0:s15L6 s15d6_0:=s15g6 (s15h 302 26 [0x819481a28642ca810b825864d026b8243a810c3314ccba181a20508c0da9d9a0204e6d49d268410ccc403074c49a60188070419823662dc5acfaf6377190ee9f,0x462e6606c5181a3f44431762581c9294acf39b3ca2c8f5065900b4074c6c20bdc148ee754c1e0a7b4596e744462ed236420709d8cce80dca091bd9d7188c6205,0x133606dc820188c66365a62421188]) (by decide+kernel)
def s15d6_1:=s15s 21 [0x5963f34b1fabc8ed5dc76197989f98354b64623f231cc5fcc5925f575cc5b1fd1f8fee62fe61fb2f9408fc806a96f3102f8ff8fc7fc817cb247eae640b66923f,0]
set_option maxHeartbeats 0 in
theorem s15l6_1:s15L6 s15d6_1:=s15g6 (s15h 173 54 [0x685803c7e01dbf0485812fff308ea0e83fa99342c1806612ea1181b3fa5194c692547d666018918cec3a0fe83afe03b4c6f50a62c097cd0b0205e6dc4bd08c0d,0xdcda6370373c40d00f5fa0cdd8698035b2457fc4800]) (by decide+kernel)
def s15_d_6:=(s15d6_0++s15d6_1)
theorem s15_l_6:s15L6 s15_d_6:=(LA s15l6_0 s15l6_1)
def s15_x_6:=toC256 s15_d_6
set_option maxHeartbeats 0 in
theorem s15_n_6:61=s15_d_6.length:=by decide+kernel
def s15_d_7:=s15s 16 [0x5b8fc32c7e1aa3bcc3f1111f901f9428fc00fca0c7e4663b083f1371f8778ff80ec2cc7e1623f]
set_option maxHeartbeats 0 in
theorem s15_l_7:LevelN true s15_T 7 s15_d_7:=levelStep_fast (nl:=61) (nx:=s15_x_6) (s15h 307 26 [0x9cd80763ca1926144d24d74c6c16fc2e4e213780e0e14ba83ca877265bde5552c78f54e265560c9eac0405b17bc5ce2e238f620261271711c4f8ad6af8261727,0x9c5c2885a75147e62e92f8cc1c3b9b19281ff2bd9a9b586a963c7aed6715ea9b30af0faf4425fc2e4e22716a98c6f12e68f8083c54a4e2eb0416d08be2799641,0x5982e6aa0bdc9c5ca482984248bb2f5cd14e432513cc7d7b175ce5f1056e4ce09ae28b30730715e2a4558b3558ac855aa91]) s15_cfg s15_l_6 s15_n_6 rfl (by decide+kernel)
def s15_x_7:=toC256 s15_d_7
set_option maxHeartbeats 0 in
theorem s15_n_7:16=s15_d_7.length:=rfl
def s15_d_8:=s15s 1 [31]
set_option maxHeartbeats 0 in
theorem s15_l_8:LevelN true s15_T 8 s15_d_8:=levelStep_fast (nl:=16) (nx:=s15_x_7) (s15h 22 26 [0x8b052d6b45f582b8338ef1]) s15_cfg s15_l_7 s15_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 9 := lowSearch s15_B s15_l_8 (by decide +kernel)

def s16_T:Nat:=0xacf8acf8acf8acf8
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x4444444444444444,3,[2,3],false):=mkSlice (w:=2) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s16_B s1_B s1_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff00,3,[0,1,2],false):=mkSlice (w:=8) s16_B s5_B s5_L (by decide+kernel)
theorem s16_s_3:SliceProp true s16_R s16_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s16_B s3_B s3_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x4444444444444444,3,[2,3],false),(0xcccccccccccccccc,4,[0,2,3],false),(0xff00ff00ff00ff00,3,[0,1,2],false),(0x5555555555555555,4,[1,2,3],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
 · exact s16_s_3
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[8,16,32,64,0x80,0x400,0x800,0x2000,0x8000]
def s16_QM:List Nat:=[1,2,4,0x100,0x200,0x1000,0x4000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 2 [0x57d1e57b1d]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 7 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
def s16_x_3:=toC256 s16_d_3
set_option maxHeartbeats 0 in
theorem s16_n_3:2=s16_d_3.length:=rfl
def s16_d_4:=s16s 3 [0x4011f5811f57f1d]
set_option maxHeartbeats 0 in
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nl:=2) (nx:=s16_x_3) (s16h 1 7 [0]) s16_cfg s16_l_3 s16_n_3 rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
set_option maxHeartbeats 0 in
theorem s16_n_4:3=s16_d_4.length:=rfl
def s16_d_5:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nl:=3) (nx:=s16_x_4) (s16h 3 7 [0xbe]) s16_cfg s16_l_4 s16_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 6 := lowSearch s16_B s16_l_5 (by decide +kernel)

def s17_T:Nat:=0x98b098b098b098b0
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,0,4),(3,3,11)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0xf000f000f000f000,3,[0,1],true):=mkSlice (w:=12) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s17_B s5_B s5_L (by decide+kernel)
def s17_Z:List SliceD:=[(0xf000f000f000f000,3,[0,1],true),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[4,5,7,11,12,15],[0,1,2,3,6,8,9,10,13,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[16,32,0x80,0x800,0x1000,0x8000]
def s17_QM:List Nat:=[1,2,4,8,64,0x100,0x200,0x400,0x2000,0x4000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 2 2 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65541,3)) else (65537,2)) else (0,1))
def s17s:=Packed.states g_in4 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 2 [0xef1a7230ef0b126]
set_option maxHeartbeats 0 in
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s17h 0 5 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl rfl (by decide+kernel)
def s17_x_3:=toC256 s17_d_3
set_option maxHeartbeats 0 in
theorem s17_n_3:2=s17_d_3.length:=rfl
def s17_d_4:=s17s 3 [0xef170b31f0b11f]
set_option maxHeartbeats 0 in
theorem s17_l_4:LevelN true s17_T 4 s17_d_4:=levelStep_fast (nl:=2) (nx:=s17_x_3) (s17h 4 5 [95]) s17_cfg s17_l_3 s17_n_3 rfl (by decide+kernel)
def s17_x_4:=toC256 s17_d_4
set_option maxHeartbeats 0 in
theorem s17_n_4:3=s17_d_4.length:=rfl
def s17_d_5:=s17s 1 [15]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=3) (nx:=s17_x_4) (s17h 5 5 [73]) s17_cfg s17_l_4 s17_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T:Nat:=0xaca0aca0aca0aca
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s18_B s4_B s4_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[2,8,64,0x80,0x200,0x800]
def s18_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 4 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 4 := lowSearch s18_B s18_l_3 (by decide +kernel)

def s19_T:Nat:=0x88a088a088a088a0
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,4,5),(1,9,11),(2,1,5),(3,3,11)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[5,7,11,15],[0,1,2,3,4,6,8,9,10,12,13,14])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[32,0x80,0x800,0x8000]
def s19_QM:List Nat:=[1,2,4,8,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 3 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x9898989898989898
def s20_R:List Nat:=[0,1,2]
def s20_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s20_B s0_B s0_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s20_s_0
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[3,4,7],[0,1,2,5,6])
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[8,16,0x80]
def s20_QM:List Nat:=[1,2,4,32,64]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 1 1 31 3 5 32 0x421 0x7fff s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s20s:=Packed.states g_in3 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_3:=s20s 1 [7]
set_option maxHeartbeats 0 in
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s20h 0 4 [0]) s20_cfg (LevelN_nil true s20_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 4 := lowSearch s20_B s20_l_3 (by decide +kernel)

def s21_T:Nat:=0x98b0ff8098b0ff80
def s21_R:List Nat:=[0,1,2,3,4]
def s21_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,0,8),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xf0000000f0000000,3,[0,1],true):=mkSlice (w:=28) s21_B s0_B s0_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s21_B s20_B s20_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0x2222222222222222,4,[2,3,4],false):=mkSlice (w:=1) s21_B s3_B s3_L (by decide+kernel)
theorem s21_s_4:SliceProp true s21_R s21_T (0x1111111111111111,3,[2,3,4],false):=mkSlice (w:=0) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_5:SliceProp true s21_R s21_T (0x3030303030303030,4,[3,4,0],false):=mkSlice (w:=4) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_6:SliceProp true s21_R s21_T (0xff00ff00ff00ff,4,[2,0,4,1],false):=mkSlice (w:=0) s21_B s19_B s19_L (by decide+kernel)
theorem s21_s_7:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s21_B s16_B s16_L (by decide+kernel)
theorem s21_s_8:SliceProp true s21_R s21_T (0x5555555555555555,4,[3,2,4,1],false):=mkSlice (w:=0) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_9:SliceProp true s21_R s21_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s21_B s17_B s17_L (by decide+kernel)
theorem s21_s_10:SliceProp true s21_R s21_T (0x5050505050505050,3,[3,4,1],false):=mkSlice (w:=4) s21_B s4_B s4_L (by decide+kernel)
theorem s21_s_11:SliceProp true s21_R s21_T (0xf000f000f000f0,3,[0,4,1],false):=mkSlice (w:=4) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_12:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false):=mkSlice (w:=4) s21_B s6_B s6_L (by decide+kernel)
theorem s21_s_13:SliceProp true s21_R s21_T (0xaaaa0000aaaa0000,3,[1,2,3],false):=mkSlice (w:=17) s21_B s5_B s5_L (by decide+kernel)
theorem s21_s_14:SliceProp true s21_R s21_T (0xf000f000f000f000,4,[4,0,1],true):=mkSlice (w:=12) s21_B s2_B s2_L (by decide+kernel)
def s21_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0xf0000000f0000000,3,[0,1],true),(0xff000000ff000000,4,[0,1,2],false),(0x2222222222222222,4,[2,3,4],false),(0x1111111111111111,3,[2,3,4],false),(0x3030303030303030,4,[3,4,0],false),(0xff00ff00ff00ff,4,[2,0,4,1],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0x5555555555555555,4,[3,2,4,1],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x5050505050505050,3,[3,4,1],false),(0xf000f000f000f0,3,[0,4,1],false),(0xf0f0f0f0f0f0f0f0,7,[0,1,3,4],false),(0xaaaa0000aaaa0000,3,[1,2,3],false),(0xf000f000f000f000,4,[4,0,1],true)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
 · exact s21_s_4
 · exact s21_s_5
 · exact s21_s_6
 · exact s21_s_7
 · exact s21_s_8
 · exact s21_s_9
 · exact s21_s_10
 · exact s21_s_11
 · exact s21_s_12
 · exact s21_s_13
 · exact s21_s_14
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(9,[(0,0,1)]),(12,[]),(12,[(3,1,2)]),(13,[]),(12,[(0,0,2)]),(9,[(2,0,1)]),(12,[(3,1,3)]),(12,[(0,0,3)]),(7,[(2,1,2)]),(7,[(3,2,3)]),(14,[]),(9,[(0,0,3)]),(9,[(0,0,1),(0,0,3)]),(9,[(0,0,3),(3,4,2)]),(7,[(0,2,3)]),(7,[(3,2,3),(1,4,0)])]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[7,8,9,10,11,12,13,14,15,20,21,23,27,28,31],[0,1,2,3,4,5,6,16,17,18,19,22,24,25,26,29,30])
set_option maxHeartbeats 0 in
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x100000,0x200000,0x800000,0x8000000,0x10000000,0x80000000]
def s21_QM:List Nat:=[1,2,4,8,16,32,64,0x10000,0x20000,0x40000,0x80000,0x400000,0x1000000,0x2000000,0x4000000,0x20000000,0x40000000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 28 28 0x1ffff 15 17 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (41,7) else (39,7)) else (bif bt v 6 then (34,7) else (33,7))) else (bif bt v 5 then (bif bt v 6 then (32,7) else (15,7)) else (bif bt v 6 then (13,7) else (10,7)))) else (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (bif bt v 5 then (18,6) else (12,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65539,5)) else (bif bt v 4 then (11,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (65542,4) else (65541,4)) else (bif bt v 3 then (9,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65537,3) else (1,3)) else (0,2)))
def s21s:=Packed.states g_in5 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 5 [0x2c28ec2c461731b02c469f31e02c4b0cb8252b064b]
set_option maxHeartbeats 0 in
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 31 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
set_option maxHeartbeats 0 in
theorem s21_n_4:5=s21_d_4.length:=rfl
def s21_d_5:=s21s 36 [0xb0e3b3f11f865858e636858e61fb3e05886f9783bc2c731f02c4614bc16234e5a1690b12e1f789493c4a4fb49e7d62524f1293e92789485b93c32c4a49e7ce3f,0xc7319f320196c7ff313d63c7e1fa3f3840ba7ee3f185cc4f3f51fac68ec69f316c69d62cb634eb125b1851a72d9618fc5a7317432f30599b47f730599f0fcc7e,0x2018ec32c8]
set_option maxHeartbeats 0 in
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nl:=5) (nx:=s21_x_4) (s21h 40 31 [0x13be4e19f95309e6f053dc75be7cdfb7e27e01e4be73]) s21_cfg s21_l_4 s21_n_4 rfl (by decide+kernel)
def s21_x_5:=toC256 s21_d_5
set_option maxHeartbeats 0 in
theorem s21_n_5:36=s21_d_5.length:=rfl
abbrev s21L6:=LevelN true s21_T 6
theorem s21g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s21_T 5 28 28 36 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s21_PM s21_QM s21_C16 s21_K16 s21_t.perms s21_x_5 Wp hs=true):s21L6 Wp:=levelStep_fast (nl:=36) (nx:=s21_x_5) hs s21_cfg s21_l_5 s21_n_5 rfl h
def s21d6_0:=s21s 40 [0x5f1851f8778c297cffc7e34e3b0ef1a72d8b48fc2cc2dcbe1961665fcc1665d1fb1f9fe8fc2c42dcbe1961625f0b1cc5d081625e0ef0b12f0948bc4a47e7f63f,0xcc5925f1fd1f8fee62fe61fb2f9408ff3102f8ff8fc7fc817cb247e6923f349205f2c717ee1f6e1f9628fd6447610817c37c7e707e4fe3f0efcc]
set_option maxHeartbeats 0 in
theorem s21l6_0:s21L6 s21d6_0:=s21g6 (s21h 246 31 [0x5cc806192910fea7e192304f031ab308239e648562443b59802ac99ddd8ae0a940346465833ea6181467bc90c2ffeb11a75e6018ae72e318c3dcdbdafc852b29,0x90505c1129403f511329b32725c905272593909413dc46403910365c42ab279ac9c9e892c9cab93e10c43bfc55228caca085d3c0823b343a32e09454]) (by decide+kernel)
def s21d6_1:=s21s 5 [0x1658fcd2c7e197989e4623f231cc5f]
set_option maxHeartbeats 0 in
theorem s21l6_1:s21L6 s21d6_1:=s21g6 (s21h 32 64 [0x564d26890315c23a5b45497300cac9e1624]) (by decide+kernel)
def s21_d_6:=(s21d6_0++s21d6_1)
theorem s21_l_6:s21L6 s21_d_6:=(LA s21l6_0 s21l6_1)
def s21_x_6:=toC256 s21_d_6
set_option maxHeartbeats 0 in
theorem s21_n_6:45=s21_d_6.length:=by decide+kernel
def s21_d_7:=s21s 13 [0x16e3f0cb1fe61f8888fc80fca147e007e5063f083f1371f8778fc2cc7e1623f]
set_option maxHeartbeats 0 in
theorem s21_l_7:LevelN true s21_T 7 s21_d_7:=levelStep_fast (nl:=45) (nx:=s21_x_6) (s21h 189 31 [0x59a96c7f22c0e0a7440f0dee6044db84da08e18452c61a1fd1e4b57ee9c5543da18b864b8b03c0c6e4a445021ed1f7cd8e4b66741fe1862dbb0c1b5fbded0e60,0x20d67a97436b016d4406b51fd59a93476e3a8820e05b7fa4d5b21730d366f76e207c1b710214a212d8e04]) s21_cfg s21_l_6 s21_n_6 rfl (by decide+kernel)
def s21_x_7:=toC256 s21_d_7
set_option maxHeartbeats 0 in
theorem s21_n_7:13=s21_d_7.length:=rfl
def s21_d_8:=s21s 1 [31]
set_option maxHeartbeats 0 in
theorem s21_l_8:LevelN true s21_T 8 s21_d_8:=levelStep_fast (nl:=13) (nx:=s21_x_7) (s21h 19 31 [0x318cb6f681f6621b87e]) s21_cfg s21_l_7 s21_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 9 := lowSearch s21_B s21_l_8 (by decide +kernel)

def s22_T:Nat:=0x606060606060606
def s22_R:List Nat:=[0,1,2]
def s22_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xf0f0f0f0f0f0f0f,3,[0,1],false):=mkSlice (w:=0) s22_B s0_B s0_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[1,2],[0,3,4,5,6,7])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[2,4]
def s22_QM:List Nat:=[1,8,16,32,64,0x80]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 1 63 2 6 64 65 0xfff s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in3 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_3:=s22s 1 [7]
set_option maxHeartbeats 0 in
theorem s22_l_3:LevelN true s22_T 3 s22_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 4 [0]) s22_cfg (LevelN_nil true s22_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 4 := lowSearch s22_B s22_l_3 (by decide +kernel)

def s23_T:Nat:=0x3e3e3e3e3e3e3e3e
def s23_R:List Nat:=[0,1,2]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s23_B s0_B s0_L (by decide+kernel)
def s23_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,4,8,16,32]
def s23_QM:List Nat:=[1,64,0x80]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 7 5 3 8 0x1249 0x7fff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in3 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [7]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 4 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0x889a889a889a889a
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,1,9)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s24_B s22_B s22_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s24_B s7_B s7_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s24_B s23_B s23_L (by decide+kernel)
def s24_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[1,3,4,7,11,15],[0,2,5,6,8,9,10,12,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[2,8,16,0x80,0x800,0x8000]
def s24_QM:List Nat:=[1,4,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s24s:=Packed.states g_in4 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [15]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 6 6 [43]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x6e006e006e006e
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xff00ff00ff00ff,4,[0,1,2],false):=mkSlice (w:=0) s25_B s14_B s14_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xff00ff00ff00ff,4,[0,1,2],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,2,3,5,6],[0,4,7,8,9,10,11,12,13,14,15])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,4,8,32,64]
def s25_QM:List Nat:=[1,16,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 4 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0x2e002e002e002e
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
def s26_Z:List SliceD:=[]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=fun _ h=>by cases h
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,32]
def s26_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 3 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T:Nat:=0x808087aa808087aa
def s27_R:List Nat:=[0,1,2,3,4]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,9,11),(2,8,12),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xaa00aa00aa00aa00,4,[4,1,2],true):=mkSlice (w:=9) s27_B s23_B s23_L (by decide+kernel)
theorem s27_s_1:SliceProp true s27_R s27_T (0xaaaa0000aaaa,4,[3,1,2],true):=mkSlice (w:=1) s27_B s2_B s2_L (by decide+kernel)
theorem s27_s_2:SliceProp true s27_R s27_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s27_B s24_B s24_L (by decide+kernel)
theorem s27_s_3:SliceProp true s27_R s27_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s27_B s22_B s22_L (by decide+kernel)
theorem s27_s_4:SliceProp true s27_R s27_T (0xf0f00000f0f,4,[0,3,1],false):=mkSlice (w:=0) s27_B s14_B s14_L (by decide+kernel)
theorem s27_s_5:SliceProp true s27_R s27_T (0xffff0000ffff,6,[0,1,2,3],false):=mkSlice (w:=0) s27_B s11_B s11_L (by decide+kernel)
theorem s27_s_6:SliceProp true s27_R s27_T (0xcc00cc00cc00cc00,4,[4,0,2],true):=mkSlice (w:=10) s27_B s23_B s23_L (by decide+kernel)
theorem s27_s_7:SliceProp true s27_R s27_T (0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false):=mkSlice (w:=0) s27_B s25_B s25_L (by decide+kernel)
theorem s27_s_8:SliceProp true s27_R s27_T (0x3333333333333333,4,[0,3,2,4],false):=mkSlice (w:=0) s27_B s26_B s26_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xaa00aa00aa00aa00,4,[4,1,2],true),(0xaaaa0000aaaa,4,[3,1,2],true),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xf0f00000f0f,4,[0,3,1],false),(0xffff0000ffff,6,[0,1,2,3],false),(0xcc00cc00cc00cc00,4,[4,0,2],true),(0xf0f0f0f0f0f0f0f,5,[0,3,1,4],false),(0x3333333333333333,4,[0,3,2,4],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s27_s_0
 · exact s27_s_1
 · exact s27_s_2
 · exact s27_s_3
 · exact s27_s_4
 · exact s27_s_5
 · exact s27_s_6
 · exact s27_s_7
 · exact s27_s_8
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,5,7,8,9,10,15,23,31],[0,2,4,6,11,12,13,14,16,17,18,19,20,21,22,24,25,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,32,0x80,0x100,0x200,0x400,0x8000,0x800000,0x80000000]
def s27_QM:List Nat:=[1,4,16,64,0x800,0x1000,0x2000,0x4000,0x10000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 9 9 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (65537,4)) else (65541,3)) else (2,2)) else (bif bt v 1 then (1,2) else (0,2)))
def s27s:=Packed.states g_in5 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_5:=s27s 1 [0xb261625d]
set_option maxHeartbeats 0 in
theorem s27_l_5:LevelN true s27_T 5 s27_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s27h 1 12 [1]) s27_cfg (LevelN_nil true s27_T 4) rfl rfl (by decide+kernel)
def s27_x_5:=toC256 s27_d_5
set_option maxHeartbeats 0 in
theorem s27_n_5:1=s27_d_5.length:=rfl
def s27_d_6:=s27s 3 [0x2008fc6a47e1623d]
set_option maxHeartbeats 0 in
theorem s27_l_6:LevelN true s27_T 6 s27_d_6:=levelStep_fast (nl:=1) (nx:=s27_x_5) (s27h 31 12 [0x1122ae068287ca1880b76]) s27_cfg s27_l_5 s27_n_5 rfl (by decide+kernel)
def s27_x_6:=toC256 s27_d_6
set_option maxHeartbeats 0 in
theorem s27_n_6:3=s27_d_6.length:=rfl
def s27_d_7:=s27s 1 [31]
set_option maxHeartbeats 0 in
theorem s27_l_7:LevelN true s27_T 7 s27_d_7:=levelStep_fast (nl:=3) (nx:=s27_x_6) (s27h 13 12 [0xcc7465e5e]) s27_cfg s27_l_6 s27_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 8 := lowSearch s27_B s27_l_7 (by decide +kernel)

def s28_T:Nat:=0x3ceff0a03ceff0a
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,16,18),(2,1,5),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0x505000005050000,3,[1,3],false):=mkSlice (w:=16) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s28_B s8_B s8_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0xf0f00000f0f0000,4,[0,1,3],false):=mkSlice (w:=16) s28_B s23_B s23_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0x8080808080808080,3,[3,4],false):=mkSlice (w:=7) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0x8888888888888888,4,[3,4,2],true):=mkSlice (w:=3) s28_B s20_B s20_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0x404040404040404,3,[3,4],false):=mkSlice (w:=2) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true):=mkSlice (w:=1) s28_B s17_B s17_L (by decide+kernel)
theorem s28_s_8:SliceProp true s28_R s28_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s28_B s12_B s12_L (by decide+kernel)
def s28_Z:List SliceD:=[(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0x505000005050000,3,[1,3],false),(0x5555000055550000,4,[1,2,3],false),(0xf0f00000f0f0000,4,[0,1,3],false),(0x8080808080808080,3,[3,4],false),(0x8888888888888888,4,[3,4,2],true),(0x404040404040404,3,[3,4],false),(0xaaaaaaaaaaaaaaaa,6,[4,3,2,1],true),(0x5555555555555555,6,[1,2,3,4],false)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s28_s_0
 · exact s28_s_1
 · exact s28_s_2
 · exact s28_s_3
 · exact s28_s_4
 · exact s28_s_5
 · exact s28_s_6
 · exact s28_s_7
 · exact s28_s_8
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(7,[(0,0,3)]),(7,[(0,0,1)]),(7,[(0,0,1),(0,0,3)]),(7,[(2,0,1)])]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,3,8,9,10,11,12,13,14,15,17,18,19,22,23,24,25],[0,2,4,5,6,7,16,20,21,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,8,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x400000,0x800000,0x1000000,0x2000000]
def s28_QM:List Nat:=[1,4,16,32,64,0x80,0x10000,0x100000,0x200000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 13 13 0x7fff 17 15 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (65540,6) else (65538,6)) else (65544,5)) else (bif bt v 4 then (65542,5) else (65539,5))) else (bif bt v 3 then (bif bt v 4 then (16,5) else (10,5)) else (8,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (bif bt v 2 then (7,3) else (1,3)) else (0,2)))
def s28s:=Packed.states g_in5 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_3:=s28s 1 [0x46a19650e61]
set_option maxHeartbeats 0 in
theorem s28_l_3:LevelN true s28_T 3 s28_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 16 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide+kernel)
def s28_x_3:=toC256 s28_d_3
set_option maxHeartbeats 0 in
theorem s28_n_3:1=s28_d_3.length:=rfl
def s28_d_4:=s28s 8 [0xcb1112813291a86588899432ca1c444d250e69a592352872c91a86591cb1c4449a22258a4d]
set_option maxHeartbeats 0 in
theorem s28_l_4:LevelN true s28_T 4 s28_d_4:=levelStep_fast (nl:=1) (nx:=s28_x_3) (s28h 2 16 [57]) s28_cfg s28_l_3 s28_n_3 rfl (by decide+kernel)
def s28_x_4:=toC256 s28_d_4
set_option maxHeartbeats 0 in
theorem s28_n_4:8=s28_d_4.length:=rfl
def s28_d_5:=s28s 19 [0xc32c2dc9eb2a3f0cb11126888940974444d34ba46a2225d1114052e94388896432c4449e5023f2351f888942974b1c7e69a3f1112832e9628fd0147e50650a5d,0x2cb8f]
set_option maxHeartbeats 0 in
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nl:=8) (nx:=s28_x_4) (s28h 65 16 [0x51a8afe29a411955a64604aa3d99184782c152d14bc14264bd9919325e]) s28_cfg s28_l_4 s28_n_4 rfl (by decide+kernel)
def s28_x_5:=toC256 s28_d_5
set_option maxHeartbeats 0 in
theorem s28_n_5:19=s28_d_5.length:=rfl
def s28_d_6:=s28s 7 [0x2dc7e1963fcc3d1111e8888fca147e5063f]
set_option maxHeartbeats 0 in
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nl:=19) (nx:=s28_x_5) (s28h 78 16 [0x1a13b8d09b40a468f4aea7095c0c222f79cda040aad09d2b4c70c3bca82146cc3b0fd2620d4c]) s28_cfg s28_l_5 s28_n_5 rfl (by decide+kernel)
def s28_x_6:=toC256 s28_d_6
set_option maxHeartbeats 0 in
theorem s28_n_6:7=s28_d_6.length:=rfl
def s28_d_7:=s28s 1 [31]
set_option maxHeartbeats 0 in
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nl:=7) (nx:=s28_x_6) (s28h 18 16 [0xa22f98846ef7a04ab0]) s28_cfg s28_l_6 s28_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 8 := lowSearch s28_B s28_l_7 (by decide +kernel)

def s29_T:Nat:=0x3ac03ac03ac03ac
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,0,8)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xa0a0a0a0a0a0a0a,3,[1,3],false):=mkSlice (w:=1) s29_B s0_B s0_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0x3333333333333333,4,[0,3,2],false):=mkSlice (w:=0) s29_B s3_B s3_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0x5555555555555555,4,[1,3,2],false):=mkSlice (w:=0) s29_B s22_B s22_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a,3,[1,3],false),(0x3333333333333333,4,[0,3,2],false),(0x5555555555555555,4,[1,3,2],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[2,3,5,7,8,9],[0,1,4,6,10,11,12,13,14,15])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[4,8,32,0x80,0x100,0x200]
def s29_QM:List Nat:=[1,2,16,64,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 3 3 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_5:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s29h 4 6 [5]) s29_cfg (LevelN_nil true s29_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 6 := lowSearch s29_B s29_l_5 (by decide +kernel)

def s30_T:Nat:=0x1e1e1e1e1e1e1e1e
def s30_R:List Nat:=[0,1,2]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
theorem s30_s_0:SliceProp true s30_R s30_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s30_B s0_B s0_L (by decide+kernel)
def s30_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=by
 intro s hs;simp only [s30_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s30_s_0
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide+kernel)) (by decide+kernel)
def s30_PM:List Nat:=[2,4,8,16]
def s30_QM:List Nat:=[1,32,64,0x80]
def s30_C16:=toC16 s30_t.cuts
def s30_K16:=toC16 (s30_t.kws.map mkKwM)
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 1 1 15 4 4 16 0x1111 0xffff s30_PM s30_QM s30_C16 s30_K16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in3 g_bank 11
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [7]
set_option maxHeartbeats 0 in
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s30h 0 4 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 4 := lowSearch s30_B s30_l_3 (by decide +kernel)

def s31_T:Nat:=0xaaafccd8aaafccd8
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,2,10),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s31_B s29_B s29_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0x3333333333333333,6,[4,0,2,3],false):=mkSlice (w:=0) s31_B s24_B s24_L (by decide+kernel)
theorem s31_s_3:SliceProp true s31_R s31_T (0xcc00cc00cc00cc,4,[0,2,4],false):=mkSlice (w:=2) s31_B s1_B s1_L (by decide+kernel)
theorem s31_s_4:SliceProp true s31_R s31_T (0xff00ff00ff00ff,6,[0,1,4,2],false):=mkSlice (w:=0) s31_B s9_B s9_L (by decide+kernel)
theorem s31_s_5:SliceProp true s31_R s31_T (0xc0c0c0c0c0c0c0c,4,[0,3,4],false):=mkSlice (w:=2) s31_B s1_B s1_L (by decide+kernel)
theorem s31_s_6:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false):=mkSlice (w:=0) s31_B s16_B s16_L (by decide+kernel)
def s31_Z:List SliceD:=[(0x4444444444444444,4,[2,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x3333333333333333,6,[4,0,2,3],false),(0xcc00cc00cc00cc,4,[0,2,4],false),(0xff00ff00ff00ff,6,[0,1,4,2],false),(0xc0c0c0c0c0c0c0c,4,[0,3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,4,3],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
 · exact s31_s_3
 · exact s31_s_4
 · exact s31_s_5
 · exact s31_s_6
def s31_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[])]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[],[[]],[3,4,6,7,10,11,14,15,16,17,18,19,21,23,25,27,29,31],[0,1,2,5,8,9,12,13,20,22,24,26,28,30])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,16,64,0x80,0x400,0x800,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x200000,0x800000,0x2000000,0x8000000,0x20000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,32,0x100,0x200,0x1000,0x2000,0x100000,0x400000,0x1000000,0x4000000,0x10000000,0x40000000]
def s31_C16:=toC16 s31_t.cuts
def s31_K16:=toC16 (s31_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 7 7 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s31_PM s31_QM s31_C16 s31_K16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65537,3) else (2,3)) else (0,2)) else (65541,1))
def s31s:=Packed.states g_in5 g_bank 11
def s31h:=Packed.hints s31_code
def s31_d_6:=s31s 1 [0x46e3d]
set_option maxHeartbeats 0 in
theorem s31_l_6:LevelN true s31_T 6 s31_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s31h 4 10 [0x2113]) s31_cfg (LevelN_nil true s31_T 5) rfl rfl (by decide+kernel)
def s31_x_6:=toC256 s31_d_6
set_option maxHeartbeats 0 in
theorem s31_n_6:1=s31_d_6.length:=rfl
def s31_d_7:=s31s 1 [31]
set_option maxHeartbeats 0 in
theorem s31_l_7:LevelN true s31_T 7 s31_d_7:=levelStep_fast (nl:=1) (nx:=s31_x_6) (s31h 7 10 [0x88cfc1]) s31_cfg s31_l_6 s31_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 8 := lowSearch s31_B s31_l_7 (by decide +kernel)

def s32_T:Nat:=0xff20ff20ff20ff2
def s32_R:List Nat:=[0,1,2,3]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,0,8)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s32_B s23_B s23_L (by decide+kernel)
def s32_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[],[[]],[1,4,5,6,7,8,9,10,11],[0,2,3,12,13,14,15])
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,16,32,64,0x80,0x100,0x200,0x400,0x800]
def s32_QM:List Nat:=[1,4,8,0x1000,0x2000,0x4000,0x8000]
def s32_C16:=toC16 s32_t.cuts
def s32_K16:=toC16 (s32_t.kws.map mkKwM)
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 1 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s32_PM s32_QM s32_C16 s32_K16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in4 g_bank 11
def s32h:=Packed.hints s32_code
def s32_d_4:=s32s 1 [15]
set_option maxHeartbeats 0 in
theorem s32_l_4:LevelN true s32_T 4 s32_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s32h 0 4 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def s33_T:Nat:=0xaa20aa20aa20aa2
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,3,7),(3,3,11)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s33_B s2_B s2_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[],[[]],[1,5,7,9,11],[0,2,3,4,6,8,10,12,13,14,15])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[2,32,0x80,0x200,0x800]
def s33_QM:List Nat:=[1,4,8,16,64,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s33_C16:=toC16 s33_t.cuts
def s33_K16:=toC16 (s33_t.kws.map mkKwM)
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 1 0x7ff 5 11 0x800 0x100200400801 0x7fffffffffffff s33_PM s33_QM s33_C16 s33_K16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 11
def s33h:=Packed.hints s33_code
def s33_d_4:=s33s 1 [15]
set_option maxHeartbeats 0 in
theorem s33_l_4:LevelN true s33_T 4 s33_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s33h 0 4 [0]) s33_cfg (LevelN_nil true s33_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 5 := lowSearch s33_B s33_l_4 (by decide +kernel)

def s34_T:Nat:=0xee00ee00ee00ee0
def s34_R:List Nat:=[0,1,2,3]
def s34_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,1,5),(3,1,9)]
theorem s34_B:baseOK s34_T s34_R s34_E=true:=by decide+kernel
theorem s34_s_0:SliceProp true s34_R s34_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s34_B s2_B s2_L (by decide+kernel)
def s34_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false)]
theorem s34_Z_ok:∀ s ∈ s34_Z,SliceProp true s34_R s34_T s:=by
 intro s hs;simp only [s34_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s34_s_0
def s34_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s34_t:Tabs:=(s34_C.map (mkCut true s34_Z),[],[[]],[5,6,7,9,10,11],[0,1,2,3,4,8,12,13,14,15])
theorem s34_tp:TabsP true s34_R s34_T s34_t:=mkTabsP (cutsGood s34_Z_ok (by decide+kernel)) (by decide+kernel)
def s34_PM:List Nat:=[32,64,0x80,0x200,0x400,0x800]
def s34_QM:List Nat:=[1,2,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s34_C16:=toC16 s34_t.cuts
def s34_K16:=toC16 (s34_t.kws.map mkKwM)
theorem s34_cfg:DagCfg true s34_R s34_T s34_E s34_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s34_PM s34_QM s34_C16 s34_K16:=mkDagCfg s34_B s34_tp (by decide+kernel)
def s34_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s34s:=Packed.states g_in4 g_bank 11
def s34h:=Packed.hints s34_code
def s34_d_4:=s34s 1 [15]
set_option maxHeartbeats 0 in
theorem s34_l_4:LevelN true s34_T 4 s34_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s34h 0 4 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T:Nat:=0xeea0eea0eea0eea
def s35_R:List Nat:=[0,1,2,3]
def s35_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10)]
theorem s35_B:baseOK s35_T s35_R s35_E=true:=by decide+kernel
theorem s35_s_0:SliceProp true s35_R s35_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s35_B s23_B s23_L (by decide+kernel)
def s35_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s35_Z_ok:∀ s ∈ s35_Z,SliceProp true s35_R s35_T s:=by
 intro s hs;simp only [s35_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s35_s_0
def s35_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s35_t:Tabs:=(s35_C.map (mkCut true s35_Z),[],[[]],[1,3,5,6,7,9,10,11],[0,2,4,8,12,13,14,15])
theorem s35_tp:TabsP true s35_R s35_T s35_t:=mkTabsP (cutsGood s35_Z_ok (by decide+kernel)) (by decide+kernel)
def s35_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800]
def s35_QM:List Nat:=[1,4,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s35_C16:=toC16 s35_t.cuts
def s35_K16:=toC16 (s35_t.kws.map mkKwM)
theorem s35_cfg:DagCfg true s35_R s35_T s35_E s35_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s35_PM s35_QM s35_C16 s35_K16:=mkDagCfg s35_B s35_tp (by decide+kernel)
def s35_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s35s:=Packed.states g_in4 g_bank 11
def s35h:=Packed.hints s35_code
def s35_d_4:=s35s 1 [15]
set_option maxHeartbeats 0 in
theorem s35_l_4:LevelN true s35_T 4 s35_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s35h 0 4 [0]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def s36_T:Nat:=0xeeee0a00eeee0a
def s36_R:List Nat:=[0,1,2,3,4]
def s36_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,1,5),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s36_B:baseOK s36_T s36_R s36_E=true:=by decide+kernel
theorem s36_s_0:SliceProp true s36_R s36_T (0x2222222222222222,4,[3,4,2],true):=mkSlice (w:=1) s36_B s20_B s20_L (by decide+kernel)
theorem s36_s_1:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false):=mkSlice (w:=0) s36_B s35_B s35_L (by decide+kernel)
theorem s36_s_2:SliceProp true s36_R s36_T (0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false):=mkSlice (w:=4) s36_B s34_B s34_L (by decide+kernel)
theorem s36_s_3:SliceProp true s36_R s36_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s36_B s33_B s33_L (by decide+kernel)
theorem s36_s_4:SliceProp true s36_R s36_T (0xcccccccccccccccc,5,[0,2,3,4],false):=mkSlice (w:=2) s36_B s32_B s32_L (by decide+kernel)
theorem s36_s_5:SliceProp true s36_R s36_T (0x505050505050505,4,[1,3,4],false):=mkSlice (w:=0) s36_B s2_B s2_L (by decide+kernel)
def s36_Z:List SliceD:=[(0x2222222222222222,4,[3,4,2],true),(0xf0f0f0f0f0f0f0f,5,[0,1,3,4],false),(0xf0f0f0f0f0f0f0f0,5,[0,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0xcccccccccccccccc,5,[0,2,3,4],false),(0x505050505050505,4,[1,3,4],false)]
theorem s36_Z_ok:∀ s ∈ s36_Z,SliceProp true s36_R s36_T s:=by
 intro s hs;simp only [s36_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s36_s_0
 · exact s36_s_1
 · exact s36_s_2
 · exact s36_s_3
 · exact s36_s_4
 · exact s36_s_5
def s36_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s36_t:Tabs:=(s36_C.map (mkCut true s36_Z),[],[[]],[1,3,9,10,11,13,14,15,17,18,19,21,22,23],[0,2,4,5,6,7,8,12,16,20,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s36_tp:TabsP true s36_R s36_T s36_t:=mkTabsP (cutsGood s36_Z_ok (by decide+kernel)) (by decide+kernel)
def s36_PM:List Nat:=[2,8,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x400000,0x800000]
def s36_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x1000,0x10000,0x100000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s36_C16:=toC16 s36_t.cuts
def s36_K16:=toC16 (s36_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s36_cfg:DagCfg true s36_R s36_T s36_E s36_t 6 6 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s36_PM s36_QM s36_C16 s36_K16:=mkDagCfg s36_B s36_tp (by decide+kernel)
def s36_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65540,4) else (65537,4)) else (65544,3)) else (bif bt v 2 then (65541,3) else (65539,3))) else (bif bt v 1 then (bif bt v 2 then (7,3) else (2,3)) else (bif bt v 2 then (1,3) else (0,3))))
def s36s:=Packed.states g_in5 g_bank 11
def s36h:=Packed.hints s36_code
def s36_d_4:=s36s 1 [0x47219647]
set_option maxHeartbeats 0 in
theorem s36_l_4:LevelN true s36_T 4 s36_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s36h 0 9 [0]) s36_cfg (LevelN_nil true s36_T 3) rfl rfl (by decide+kernel)
def s36_x_4:=toC256 s36_d_4
set_option maxHeartbeats 0 in
theorem s36_n_4:1=s36_d_4.length:=rfl
def s36_d_5:=s36s 4 [0xb71facc8fc8e47e1963f]
set_option maxHeartbeats 0 in
theorem s36_l_5:LevelN true s36_T 5 s36_d_5:=levelStep_fast (nl:=1) (nx:=s36_x_4) (s36h 12 9 [0x3e054b3a3b305]) s36_cfg s36_l_4 s36_n_4 rfl (by decide+kernel)
def s36_x_5:=toC256 s36_d_5
set_option maxHeartbeats 0 in
theorem s36_n_5:4=s36_d_5.length:=rfl
def s36_d_6:=s36s 1 [31]
set_option maxHeartbeats 0 in
theorem s36_l_6:LevelN true s36_T 6 s36_d_6:=levelStep_fast (nl:=4) (nx:=s36_x_5) (s36h 6 9 [0x1b220]) s36_cfg s36_l_5 s36_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s36_L : LowN true s36_R s36_T 7 := lowSearch s36_B s36_l_6 (by decide +kernel)

def s37_T:Nat:=0xaccfa000accfa
def s37_R:List Nat:=[0,1,2,3,4]
def s37_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,1,9),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s37_B:baseOK s37_T s37_R s37_E=true:=by decide+kernel
theorem s37_s_0:SliceProp true s37_R s37_T (0xcc00cc00cc00cc,3,[0,2,4],false):=mkSlice (w:=2) s37_B s4_B s4_L (by decide+kernel)
theorem s37_s_1:SliceProp true s37_R s37_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s37_B s18_B s18_L (by decide+kernel)
theorem s37_s_2:SliceProp true s37_R s37_T (0x3333333333333333,4,[0,2,4,3],false):=mkSlice (w:=0) s37_B s26_B s26_L (by decide+kernel)
def s37_Z:List SliceD:=[(0xcc00cc00cc00cc,3,[0,2,4],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0x3333333333333333,4,[0,2,4,3],false)]
theorem s37_Z_ok:∀ s ∈ s37_Z,SliceProp true s37_R s37_T s:=by
 intro s hs;simp only [s37_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s37_s_0
 · exact s37_s_1
 · exact s37_s_2
def s37_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s37_t:Tabs:=(s37_C.map (mkCut true s37_Z),[],[[]],[1,3,4,5,6,7,10,11,14,15,17,19],[0,2,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s37_tp:TabsP true s37_R s37_T s37_t:=mkTabsP (cutsGood s37_Z_ok (by decide+kernel)) (by decide+kernel)
def s37_PM:List Nat:=[2,8,16,32,64,0x80,0x400,0x800,0x4000,0x8000,0x20000,0x80000]
def s37_QM:List Nat:=[1,4,0x100,0x200,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s37_C16:=toC16 s37_t.cuts
def s37_K16:=toC16 (s37_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s37_cfg:DagCfg true s37_R s37_T s37_E s37_t 3 3 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s37_PM s37_QM s37_C16 s37_K16:=mkDagCfg s37_B s37_tp (by decide+kernel)
def s37_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65541,1) else (0,1))
def s37s:=Packed.states g_in5 g_bank 11
def s37h:=Packed.hints s37_code
def s37_d_5:=s37s 1 [31]
set_option maxHeartbeats 0 in
theorem s37_l_5:LevelN true s37_T 5 s37_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s37h 4 6 [36]) s37_cfg (LevelN_nil true s37_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s37_L : LowN true s37_R s37_T 6 := lowSearch s37_B s37_l_5 (by decide +kernel)

def s38_T:Nat:=0xaafcaafcaafcaafc
def s38_R:List Nat:=[0,1,2,3]
def s38_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,0,4),(3,1,9)]
theorem s38_B:baseOK s38_T s38_R s38_E=true:=by decide+kernel
theorem s38_s_0:SliceProp true s38_R s38_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s38_B s5_B s5_L (by decide+kernel)
def s38_Z:List SliceD:=[(0x3333333333333333,3,[0,2,3],false)]
theorem s38_Z_ok:∀ s ∈ s38_Z,SliceProp true s38_R s38_T s:=by
 intro s hs;simp only [s38_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s38_s_0
def s38_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s38_t:Tabs:=(s38_C.map (mkCut true s38_Z),[],[[]],[2,3,4,5,6,7,9,11,13,15],[0,1,8,10,12,14])
theorem s38_tp:TabsP true s38_R s38_T s38_t:=mkTabsP (cutsGood s38_Z_ok (by decide+kernel)) (by decide+kernel)
def s38_PM:List Nat:=[4,8,16,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s38_QM:List Nat:=[1,2,0x100,0x400,0x1000,0x4000]
def s38_C16:=toC16 s38_t.cuts
def s38_K16:=toC16 (s38_t.kws.map mkKwM)
theorem s38_cfg:DagCfg true s38_R s38_T s38_E s38_t 1 1 63 10 6 64 0x41041041041041 0xfffffffffffffff s38_PM s38_QM s38_C16 s38_K16:=mkDagCfg s38_B s38_tp (by decide+kernel)
def s38_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s38s:=Packed.states g_in4 g_bank 11
def s38h:=Packed.hints s38_code
def s38_d_3:=s38s 1 [15]
set_option maxHeartbeats 0 in
theorem s38_l_3:LevelN true s38_T 3 s38_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s38h 0 4 [0]) s38_cfg (LevelN_nil true s38_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s38_L : LowN true s38_R s38_T 4 := lowSearch s38_B s38_l_3 (by decide +kernel)

def s39_T:Nat:=0x8888aaf08888aaf0
def s39_R:List Nat:=[0,1,2,3,4]
def s39_E:List (Nat×Nat×Nat):=[(0,8,9),(1,17,19),(2,0,4),(3,1,9),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s39_B:baseOK s39_T s39_R s39_E=true:=by decide+kernel
theorem s39_s_0:SliceProp true s39_R s39_T (0xcccc0000cccc,3,[0,2,3],false):=mkSlice (w:=2) s39_B s5_B s5_L (by decide+kernel)
theorem s39_s_1:SliceProp true s39_R s39_T (0xff00ff00ff00ff,4,[0,1,2,4],false):=mkSlice (w:=0) s39_B s13_B s13_L (by decide+kernel)
theorem s39_s_2:SliceProp true s39_R s39_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false):=mkSlice (w:=1) s39_B s38_B s38_L (by decide+kernel)
def s39_Z:List SliceD:=[(0xcccc0000cccc,3,[0,2,3],false),(0xff00ff00ff00ff,4,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3,4],false)]
theorem s39_Z_ok:∀ s ∈ s39_Z,SliceProp true s39_R s39_T s:=by
 intro s hs;simp only [s39_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s39_s_0
 · exact s39_s_1
 · exact s39_s_2
def s39_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s39_t:Tabs:=(s39_C.map (mkCut true s39_Z),[],[[]],[4,5,6,7,9,11,13,15,19,23,27,31],[0,1,2,3,8,10,12,14,16,17,18,20,21,22,24,25,26,28,29,30])
set_option maxHeartbeats 0 in
theorem s39_tp:TabsP true s39_R s39_T s39_t:=mkTabsP (cutsGood s39_Z_ok (by decide+kernel)) (by decide+kernel)
def s39_PM:List Nat:=[16,32,64,0x80,0x200,0x800,0x2000,0x8000,0x80000,0x800000,0x8000000,0x80000000]
def s39_QM:List Nat:=[1,2,4,8,0x100,0x400,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x200000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x40000000]
def s39_C16:=toC16 s39_t.cuts
def s39_K16:=toC16 (s39_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s39_cfg:DagCfg true s39_R s39_T s39_E s39_t 3 3 0xfffff 12 20 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s39_PM s39_QM s39_C16 s39_K16:=mkDagCfg s39_B s39_tp (by decide+kernel)
def s39_code (v:Nat):Nat×Nat:=(bif bt v 0 then (1,1) else (0,1))
def s39s:=Packed.states g_in5 g_bank 11
def s39h:=Packed.hints s39_code
def s39_d_5:=s39s 1 [31]
set_option maxHeartbeats 0 in
theorem s39_l_5:LevelN true s39_T 5 s39_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s39h 4 6 [5]) s39_cfg (LevelN_nil true s39_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s39_L : LowN true s39_R s39_T 6 := lowSearch s39_B s39_l_5 (by decide +kernel)

def s40_T:Nat:=0x3ce03ce03ce03ce
def s40_R:List Nat:=[0,1,2,3]
def s40_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,1,5),(3,0,8)]
theorem s40_B:baseOK s40_T s40_R s40_E=true:=by decide+kernel
theorem s40_s_0:SliceProp true s40_R s40_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s40_B s23_B s23_L (by decide+kernel)
def s40_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s40_Z_ok:∀ s ∈ s40_Z,SliceProp true s40_R s40_T s:=by
 intro s hs;simp only [s40_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s40_s_0
def s40_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s40_t:Tabs:=(s40_C.map (mkCut true s40_Z),[],[[]],[1,2,3,6,7,8,9],[0,4,5,10,11,12,13,14,15])
theorem s40_tp:TabsP true s40_R s40_T s40_t:=mkTabsP (cutsGood s40_Z_ok (by decide+kernel)) (by decide+kernel)
def s40_PM:List Nat:=[2,4,8,64,0x80,0x100,0x200]
def s40_QM:List Nat:=[1,16,32,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s40_C16:=toC16 s40_t.cuts
def s40_K16:=toC16 (s40_t.kws.map mkKwM)
theorem s40_cfg:DagCfg true s40_R s40_T s40_E s40_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s40_PM s40_QM s40_C16 s40_K16:=mkDagCfg s40_B s40_tp (by decide+kernel)
def s40_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s40s:=Packed.states g_in4 g_bank 11
def s40h:=Packed.hints s40_code
def s40_d_4:=s40s 1 [15]
set_option maxHeartbeats 0 in
theorem s40_l_4:LevelN true s40_T 4 s40_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s40h 0 4 [0]) s40_cfg (LevelN_nil true s40_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s40_L : LowN true s40_R s40_T 5 := lowSearch s40_B s40_l_4 (by decide +kernel)

def s41_T:Nat:=0x2acc2acc2acc2acc
def s41_R:List Nat:=[0,1,2,3]
def s41_E:List (Nat×Nat×Nat):=[(0,8,9),(1,0,2),(2,11,15),(3,1,9)]
theorem s41_B:baseOK s41_T s41_R s41_E=true:=by decide+kernel
theorem s41_s_0:SliceProp true s41_R s41_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s41_B s3_B s3_L (by decide+kernel)
def s41_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false)]
theorem s41_Z_ok:∀ s ∈ s41_Z,SliceProp true s41_R s41_T s:=by
 intro s hs;simp only [s41_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s41_s_0
def s41_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s41_t:Tabs:=(s41_C.map (mkCut true s41_Z),[],[[]],[2,3,6,7,9,11,13],[0,1,4,5,8,10,12,14,15])
theorem s41_tp:TabsP true s41_R s41_T s41_t:=mkTabsP (cutsGood s41_Z_ok (by decide+kernel)) (by decide+kernel)
def s41_PM:List Nat:=[4,8,64,0x80,0x200,0x800,0x2000]
def s41_QM:List Nat:=[1,2,16,32,0x100,0x400,0x1000,0x4000,0x8000]
def s41_C16:=toC16 s41_t.cuts
def s41_K16:=toC16 (s41_t.kws.map mkKwM)
theorem s41_cfg:DagCfg true s41_R s41_T s41_E s41_t 1 1 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s41_PM s41_QM s41_C16 s41_K16:=mkDagCfg s41_B s41_tp (by decide+kernel)
def s41_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s41s:=Packed.states g_in4 g_bank 11
def s41h:=Packed.hints s41_code
def s41_d_4:=s41s 1 [15]
set_option maxHeartbeats 0 in
theorem s41_l_4:LevelN true s41_T 4 s41_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s41h 0 4 [0]) s41_cfg (LevelN_nil true s41_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s41_L : LowN true s41_R s41_T 5 := lowSearch s41_B s41_l_4 (by decide +kernel)

def s42_T:Nat:=0x3eee3eee3eee3eee
def s42_R:List Nat:=[0,1,2,3]
def s42_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,8,12),(3,4,12)]
theorem s42_B:baseOK s42_T s42_R s42_E=true:=by decide+kernel
theorem s42_s_0:SliceProp true s42_R s42_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s42_B s10_B s10_L (by decide+kernel)
def s42_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false)]
theorem s42_Z_ok:∀ s ∈ s42_Z,SliceProp true s42_R s42_T s:=by
 intro s hs;simp only [s42_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s42_s_0
def s42_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s42_t:Tabs:=(s42_C.map (mkCut true s42_Z),[],[[]],[1,2,3,5,6,7,9,10,11,12,13],[0,4,8,14,15])
theorem s42_tp:TabsP true s42_R s42_T s42_t:=mkTabsP (cutsGood s42_Z_ok (by decide+kernel)) (by decide+kernel)
def s42_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s42_QM:List Nat:=[1,16,0x100,0x4000,0x8000]
def s42_C16:=toC16 s42_t.cuts
def s42_K16:=toC16 (s42_t.kws.map mkKwM)
theorem s42_cfg:DagCfg true s42_R s42_T s42_E s42_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s42_PM s42_QM s42_C16 s42_K16:=mkDagCfg s42_B s42_tp (by decide+kernel)
def s42_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s42s:=Packed.states g_in4 g_bank 11
def s42h:=Packed.hints s42_code
def s42_d_4:=s42s 1 [15]
set_option maxHeartbeats 0 in
theorem s42_l_4:LevelN true s42_T 4 s42_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s42h 0 4 [0]) s42_cfg (LevelN_nil true s42_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s42_L : LowN true s42_R s42_T 5 := lowSearch s42_B s42_l_4 (by decide +kernel)

def s43_T:Nat:=0xac00ac00ac00ac
def s43_R:List Nat:=[0,1,2,3]
def s43_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s43_B:baseOK s43_T s43_R s43_E=true:=by decide+kernel
def s43_Z:List SliceD:=[]
theorem s43_Z_ok:∀ s ∈ s43_Z,SliceProp true s43_R s43_T s:=fun _ h=>by cases h
def s43_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s43_t:Tabs:=(s43_C.map (mkCut true s43_Z),[],[[]],[2,3,5,7],[0,1,4,6,8,9,10,11,12,13,14,15])
theorem s43_tp:TabsP true s43_R s43_T s43_t:=mkTabsP (cutsGood s43_Z_ok (by decide)) (by decide+kernel)
def s43_PM:List Nat:=[4,8,32,0x80]
def s43_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s43_C16:=toC16 s43_t.cuts
def s43_K16:=toC16 (s43_t.kws.map mkKwM)
theorem s43_cfg:DagCfg true s43_R s43_T s43_E s43_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s43_PM s43_QM s43_C16 s43_K16:=mkDagCfg s43_B s43_tp (by decide+kernel)
def s43_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s43s:=Packed.states g_in4 g_bank 11
def s43h:=Packed.hints s43_code
def s43_d_3:=s43s 1 [15]
set_option maxHeartbeats 0 in
theorem s43_l_3:LevelN true s43_T 3 s43_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s43h 0 3 [0]) s43_cfg (LevelN_nil true s43_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s43_L : LowN true s43_R s43_T 4 := lowSearch s43_B s43_l_3 (by decide +kernel)

def stop_T:Nat:=0xaabb5173f1e05140
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,6,7),(1,4,6),(2,2,6),(3,0,8),(4,5,21),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0x1010000010100000,3,[3,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0x5555000055550000,6,[2,3,1,5],false):=mkSlice (w:=16) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0x3000300000000000,3,[0,4],true):=mkSlice (w:=44) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0x50000000500000,3,[1,5],false):=mkSlice (w:=20) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0x300030000000000,3,[0,4],true):=mkSlice (w:=40) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0x300000003000000,3,[0,5],true):=mkSlice (w:=24) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0x101000001010000,3,[3,5],false):=mkSlice (w:=16) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xc0c0c0c000000000,3,[0,4],true):=mkSlice (w:=38) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0x3030303000000000,4,[3,0,4],true):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0x55550000,3,[2,3,1],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xff00ff0000000000,5,[1,2,0,4],true):=mkSlice (w:=40) stop_B s32_B s32_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0x33330000,3,[2,3,0],false):=mkSlice (w:=16) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,6,[4,0,2,5],false):=mkSlice (w:=10) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xf000f0000000000,4,[1,0,4],true):=mkSlice (w:=40) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xcc00cc0000000000,4,[0,4,2],false):=mkSlice (w:=42) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xc000c00000000000,3,[0,4],true):=mkSlice (w:=46) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xffff0000ffff,6,[5,2,3,1,0],false):=mkSlice (w:=0) stop_B s37_B s37_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0x3333000033330000,6,[0,2,5,3],false):=mkSlice (w:=16) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x303000003030,3,[5,3,0],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xffffffff,6,[2,4,3,1,0],false):=mkSlice (w:=0) stop_B s39_B s39_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x101010101010101,4,[3,5,4],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0x303030300000000,4,[3,0,4],true):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0x3030303030303030,7,[4,0,5,3],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0x5500000055,3,[2,5,1],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xffffffff00000000,7,[1,3,2,0,4],true):=mkSlice (w:=32) stop_B s36_B s36_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xcccccccc00000000,4,[0,4,2],false):=mkSlice (w:=34) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0x55000000550000,4,[2,5,1],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xff000000ff000000,5,[1,5,2,0],true):=mkSlice (w:=24) stop_B s40_B s40_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[5,0,3,1],false):=mkSlice (w:=16) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xf0000000f000000,4,[1,0,5],true):=mkSlice (w:=24) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0x303030303030303,6,[5,4,0,3],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0x505000005050000,4,[3,5,1],false):=mkSlice (w:=16) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xc000c000000000,3,[0,4],true):=mkSlice (w:=38) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xff000000ff0000,6,[0,2,5,1],false):=mkSlice (w:=16) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x5555,3,[2,3,1],false):=mkSlice (w:=0) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f0f0f00000000,5,[1,3,0,4],true):=mkSlice (w:=32) stop_B s35_B s35_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0x55005500550055,5,[2,5,4,1],false):=mkSlice (w:=0) stop_B s41_B s41_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0x3300000033000000,4,[5,2,0],true):=mkSlice (w:=24) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xffff,4,[2,3,1,0],false):=mkSlice (w:=0) stop_B s43_B s43_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xf000f000f000f0,7,[4,0,5,1],false):=mkSlice (w:=4) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xf000f0,3,[4,1,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0x30303030,3,[4,3,0],false):=mkSlice (w:=4) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0x33333333,4,[2,4,3,0],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xff00ff00ff00ff00,8,[1,5,2,0,4],true):=mkSlice (w:=8) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0x300030003000300,4,[0,4,5],true):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0xf0000000f0,3,[5,1,0],false):=mkSlice (w:=4) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0x505050505050505,5,[3,5,4,1],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0xcc000000cc000000,3,[0,2,5],false):=mkSlice (w:=26) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f,8,[5,4,0,3,1],false):=mkSlice (w:=0) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0x555500005555,4,[2,3,5,1],false):=mkSlice (w:=0) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xcc00cc00000000,4,[0,4,2],false):=mkSlice (w:=34) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000ffff0000,8,[0,2,3,1,5],false):=mkSlice (w:=16) stop_B s31_B s31_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0xc000c000c000c0,4,[5,0,4],true):=mkSlice (w:=6) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xff00ff00000000,5,[1,2,0,4],true):=mkSlice (w:=32) stop_B s33_B s33_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xf000f000f000f00,5,[1,0,4,5],true):=mkSlice (w:=8) stop_B s42_B s42_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0x3333333333333333,9,[4,0,2,5,3],false):=mkSlice (w:=0) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_56:SliceProp true stop_R stop_T (0xff00ff,4,[2,4,1,0],false):=mkSlice (w:=0) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_57:SliceProp true stop_R stop_T (0x30300000303,3,[5,3,0],false):=mkSlice (w:=0) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_58:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,0,4],true):=mkSlice (w:=36) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_59:SliceProp true stop_R stop_T (0x3300330033003300,6,[5,2,0,4],true):=mkSlice (w:=8) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_60:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,6,[4,0,2,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_61:SliceProp true stop_R stop_T (0x303000003030000,4,[5,0,3],false):=mkSlice (w:=16) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_62:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[5,3,0,1],false):=mkSlice (w:=0) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_63:SliceProp true stop_R stop_T (0xf0f0f0f0,4,[4,1,3,0],false):=mkSlice (w:=4) stop_B s38_B s38_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_64:SliceProp true stop_R stop_T (0xff00ff00ff00ff,9,[4,0,2,5,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_65:SliceProp true stop_R stop_T (0x3000300030003000,4,[5,0,4],true):=mkSlice (w:=12) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_66:SliceProp true stop_R stop_T (0xcc000000cc0000,3,[0,2,5],false):=mkSlice (w:=18) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_67:SliceProp true stop_R stop_T (0xcccccccccccccccc,6,[4,0,2,5],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
def stop_Z:List SliceD:=[(0x1010000010100000,3,[3,5],false),(0x5555000055550000,6,[2,3,1,5],false),(0x3000300000000000,3,[0,4],true),(0x50000000500000,3,[1,5],false),(0x300030000000000,3,[0,4],true),(0x300000003000000,3,[0,5],true),(0x101000001010000,3,[3,5],false),(0xc0c0c0c000000000,3,[0,4],true),(0x3030303000000000,4,[3,0,4],true),(0x55550000,3,[2,3,1],false),(0xff00ff0000000000,5,[1,2,0,4],true),(0x33330000,3,[2,3,0],false),(0xcc00cc00cc00cc00,6,[4,0,2,5],false),(0xf000f0000000000,4,[1,0,4],true),(0xcc00cc0000000000,4,[0,4,2],false),(0xc000c00000000000,3,[0,4],true),(0xffff0000ffff,6,[5,2,3,1,0],false),(0x3333000033330000,6,[0,2,5,3],false),(0x303000003030,3,[5,3,0],false),(0xffffffff,6,[2,4,3,1,0],false),(0x101010101010101,4,[3,5,4],false),(0x303030300000000,4,[3,0,4],true),(0x3030303030303030,7,[4,0,5,3],false),(0x5500000055,3,[2,5,1],false),(0xffffffff00000000,7,[1,3,2,0,4],true),(0xcccccccc00000000,4,[0,4,2],false),(0x55000000550000,4,[2,5,1],false),(0xff000000ff000000,5,[1,5,2,0],true),(0xf0f00000f0f0000,6,[5,0,3,1],false),(0xf0000000f000000,4,[1,0,5],true),(0x303030303030303,6,[5,4,0,3],false),(0x505000005050000,4,[3,5,1],false),(0xc000c000000000,3,[0,4],true),(0xff000000ff0000,6,[0,2,5,1],false),(0x5555,3,[2,3,1],false),(0xf0f0f0f00000000,5,[1,3,0,4],true),(0x55005500550055,5,[2,5,4,1],false),(0x3300000033000000,4,[5,2,0],true),(0xffff,4,[2,3,1,0],false),(0xf000f000f000f0,7,[4,0,5,1],false),(0xf000f0,3,[4,1,0],false),(0x30303030,3,[4,3,0],false),(0x33333333,4,[2,4,3,0],false),(0xff00ff00ff00ff00,8,[1,5,2,0,4],true),(0x300030003000300,4,[0,4,5],true),(0xf0000000f0,3,[5,1,0],false),(0x505050505050505,5,[3,5,4,1],false),(0xcc000000cc000000,3,[0,2,5],false),(0xf0f0f0f0f0f0f0f,8,[5,4,0,3,1],false),(0x555500005555,4,[2,3,5,1],false),(0xcc00cc00000000,4,[0,4,2],false),(0xffff0000ffff0000,8,[0,2,3,1,5],false),(0xc000c000c000c0,4,[5,0,4],true),(0xff00ff00000000,5,[1,2,0,4],true),(0xf000f000f000f00,5,[1,0,4,5],true),(0x3333333333333333,9,[4,0,2,5,3],false),(0xff00ff,4,[2,4,1,0],false),(0x30300000303,3,[5,3,0],false),(0xf000f000000000,4,[1,0,4],true),(0x3300330033003300,6,[5,2,0,4],true),(0xcc00cc00cc00cc,6,[4,0,2,5],false),(0x303000003030000,4,[5,0,3],false),(0xf0f00000f0f,4,[5,3,0,1],false),(0xf0f0f0f0,4,[4,1,3,0],false),(0xff00ff00ff00ff,9,[4,0,2,5,1],false),(0x3000300030003000,4,[5,0,4],true),(0xcc000000cc0000,3,[0,2,5],false),(0xcccccccccccccccc,6,[4,0,2,5],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact stop_s_66
 · exact stop_s_67
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(22,[(3,1,2)]),(22,[(0,0,2)]),(32,[]),(33,[]),(34,[]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(39,[(0,0,2)]),(41,[]),(42,[]),(43,[(2,1,3)]),(43,[]),(44,[]),(45,[]),(46,[]),(47,[]),(43,[(0,1,4)]),(48,[]),(49,[]),(12,[(0,0,1)]),(39,[(3,1,2)]),(50,[]),(43,[(0,3,4)]),(12,[(0,0,3)]),(51,[]),(52,[]),(48,[(2,0,2)]),(53,[]),(54,[]),(55,[(0,0,3)]),(56,[]),(24,[(0,3,4)]),(55,[(3,1,3)]),(57,[]),(43,[(3,3,4)]),(58,[]),(59,[]),(43,[(0,1,3)]),(60,[]),(12,[(2,0,1)]),(61,[]),(55,[(0,0,3),(1,5,1)]),(48,[(0,0,1)]),(24,[(1,3,4)]),(43,[(0,3,4),(0,1,4)]),(24,[(3,3,4)]),(43,[(0,1,4),(1,5,3)]),(55,[(0,0,1)]),(55,[(1,1,3),(0,5,0)]),(55,[(0,1,3)]),(62,[]),(55,[(2,0,3)]),(22,[(3,1,3)]),(24,[(2,3,4)]),(55,[(2,0,1),(0,5,3)]),(43,[(2,1,3),(0,5,4)]),(12,[(0,0,1),(0,0,3)]),(63,[]),(55,[(2,0,1)]),(55,[(0,0,3),(3,5,2)]),(64,[(0,0,3)]),(65,[]),(55,[(1,1,3)]),(55,[(0,0,1),(3,5,3)]),(55,[(0,0,3),(0,0,1)]),(55,[(2,1,3)]),(43,[(0,3,4),(0,4,1),(1,3,6)]),(55,[]),(43,[(0,3,4),(3,5,1)]),(64,[(3,1,3)]),(55,[(3,1,3),(3,5,0)]),(43,[(3,1,4)]),(55,[(0,1,0),(0,0,3),(1,1,6)]),(55,[(2,0,3),(1,5,1)]),(60,[(0,0,1)]),(64,[(1,1,3),(0,5,0)]),(64,[(3,1,3),(3,5,0)]),(43,[(2,1,3),(3,5,4)]),(51,[(1,1,4)]),(64,[(0,0,3),(3,5,2)]),(64,[(0,0,1)]),(43,[(0,1,4),(3,5,3)]),(64,[(2,1,3)]),(64,[(0,0,1),(3,5,3)]),(64,[(2,0,3)]),(55,[(0,0,1),(3,5,4)]),(64,[(0,0,3),(1,5,1)]),(64,[(1,1,3)]),(64,[(0,0,3),(0,0,1)]),(64,[(0,1,3)]),(64,[(2,0,1)]),(24,[(0,3,4),(1,3,4)]),(64,[(0,1,0),(0,0,3),(1,1,6)]),(64,[(2,0,1),(0,5,3)]),(64,[]),(43,[(0,1,4),(1,5,2)]),(66,[]),(43,[(0,1,3),(0,5,4)]),(55,[(0,0,3),(3,5,4)]),(43,[(0,3,4),(3,3,4)]),(55,[(2,1,3),(3,5,4)]),(64,[(2,0,3),(1,5,1)]),(55,[(3,1,3),(3,5,4)]),(55,[(0,0,3),(0,5,4)]),(22,[(0,0,3)]),(55,[(1,1,3),(0,0,5),(1,1,6)]),(55,[(3,1,4),(3,5,0)]),(33,[(3,2,3)]),(55,[(3,1,4),(3,5,3)]),(55,[(3,1,4),(0,5,3)]),(55,[(3,3,4),(3,5,0)]),(55,[(0,3,4)]),(55,[(3,1,4),(0,0,1)]),(55,[(0,0,4)]),(39,[(3,1,3)]),(55,[(0,1,2)]),(48,[(0,0,1),(1,5,2)]),(55,[(3,3,4)]),(55,[(3,1,4)]),(43,[(0,1,4),(2,5,3)]),(55,[(3,3,4),(1,5,1)]),(55,[(0,1,3),(3,5,4)]),(33,[(2,1,2)]),(64,[(0,0,1),(3,5,4)]),(55,[(0,1,4)]),(55,[(3,1,4),(2,0,1)]),(55,[(0,1,4),(3,5,3)]),(55,[(2,0,1),(0,5,4)]),(55,[(2,2,3)]),(64,[(0,1,3),(3,5,2)]),(55,[(0,0,4),(0,0,1)]),(43,[(3,3,4),(3,5,1)]),(43,[(2,1,3),(0,1,3)]),(43,[(0,1,4),(0,5,3)]),(55,[(2,2,3),(0,0,3)]),(64,[(0,0,3),(3,5,4)]),(55,[(0,0,2)]),(55,[(0,1,2),(0,0,3)]),(60,[(0,0,3)]),(60,[(2,0,1)]),(43,[(0,1,3),(3,5,4)]),(55,[(3,1,3),(3,5,2)]),(55,[(3,1,4),(0,0,3)]),(55,[(0,3,4),(3,1,4)]),(55,[(2,2,3),(3,1,3)]),(55,[(3,1,3),(0,0,2)]),(55,[(0,4,0),(0,5,3),(1,1,6)]),(55,[(0,3,4),(0,0,1)]),(55,[(3,1,3),(0,1,2)]),(43,[(0,4,1),(1,3,5),(1,2,5)]),(43,[(0,3,4),(0,4,1),(2,3,6)]),(55,[(2,4,3),(3,5,0),(1,1,6)]),(55,[(2,0,1),(0,3,4)]),(55,[(0,1,0),(3,5,4),(2,6,3)]),(55,[(3,3,4),(0,0,1)]),(43,[(0,3,4),(0,4,1),(1,2,6)]),(64,[(3,1,4)]),(64,[(2,1,3),(3,5,4)]),(43,[(0,3,4),(0,4,1),(1,3,6),(1,2,6)]),(55,[(3,1,3),(0,0,4)]),(64,[(3,1,4),(0,0,3),(2,5,6)]),(55,[(0,1,0),(3,5,4),(0,6,3)]),(55,[(3,1,4),(0,5,0)]),(55,[(0,2,0),(2,1,5),(0,0,3)]),(55,[(3,1,4),(0,0,3),(2,5,6)]),(60,[(0,0,1),(0,0,3)]),(64,[(3,1,4),(0,5,3)]),(55,[(3,3,4),(2,0,1)]),(55,[(3,1,3),(3,1,4)]),(55,[(0,1,0),(3,1,4),(0,0,3)]),(55,[(0,0,3),(1,1,5),(0,4,6)]),(55,[(0,1,0),(3,5,4),(3,6,3)]),(64,[(3,1,3),(3,5,4)]),(55,[(0,1,0),(3,5,4),(1,6,3)]),(64,[(3,1,4),(3,5,3)]),(43,[(2,1,3),(0,1,4)]),(55,[(3,1,4),(0,0,3),(1,5,6)]),(55,[(3,1,0),(0,5,3),(3,6,4)]),(64,[(0,0,3),(0,5,4)]),(64,[(3,1,4),(3,5,0)]),(55,[(0,0,3),(2,4,5),(1,6,1)]),(43,[(0,1,3),(0,1,4)]),(55,[(2,2,3),(3,5,1)]),(55,[(0,0,2),(3,5,1)]),(64,[(0,3,4)]),(43,[(0,4,1),(3,3,5),(1,2,5)]),(64,[(3,1,4),(0,0,1)]),(64,[(0,1,3),(3,5,4)]),(64,[(3,1,4),(0,0,3)]),(55,[(3,1,4),(0,0,3),(1,1,6)]),(55,[(0,1,0),(0,0,3),(2,4,6)]),(55,[(0,1,0),(3,1,4),(0,6,0)]),(64,[(3,1,0),(0,5,3),(3,6,4)]),(64,[(3,1,0),(0,5,3),(3,6,2)]),(55,[(0,1,0),(3,1,4),(0,0,3),(2,6,7)]),(55,[(0,1,0),(3,5,3),(3,6,4)]),(55,[(0,1,0),(3,5,4),(0,4,3)]),(64,[(3,1,4),(3,1,3)]),(43,[(3,3,1),(3,5,4),(0,4,1)]),(55,[(0,1,0),(2,4,3),(1,6,5)]),(55,[(3,1,4),(0,0,3),(2,4,6)]),(55,[(0,1,0),(3,5,4),(2,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,6,7)]),(60,[(0,0,3),(3,4,2)]),(64,[(0,1,0),(3,5,4),(0,6,3)]),(55,[(0,1,0),(0,0,3),(1,1,6),(0,4,7)]),(43,[(0,3,1),(3,5,4),(0,4,1)]),(55,[(3,1,4),(3,5,3),(0,4,3)]),(64,[(3,1,4),(0,0,3),(1,1,6)]),(55,[(3,1,0),(3,1,4),(3,6,0)]),(55,[(0,1,2),(1,5,3),(0,0,6)]),(55,[(0,1,0),(3,1,4),(0,0,3),(2,4,7)]),(55,[(0,0,2),(0,0,4)]),(64,[(3,1,4),(0,0,3),(2,2,6)]),(64,[(3,3,4),(0,0,1)]),(55,[(0,1,0),(3,1,4),(0,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3)]),(55,[(3,1,0),(3,1,4),(0,4,3)]),(64,[(3,1,4),(3,5,3),(3,6,2)]),(64,[(0,1,4)]),(64,[(3,1,4),(0,0,3),(1,5,6)]),(64,[(3,1,4),(2,0,1)]),(39,[(0,0,3)]),(64,[(0,1,0),(3,5,4),(2,6,3)]),(55,[(3,1,3),(3,5,4),(0,4,0)]),(64,[(0,1,0),(0,0,3),(2,4,6)]),(55,[(0,2,0),(2,1,5),(0,4,0)]),(64,[(3,1,4),(0,5,0)]),(64,[(0,0,3),(2,2,5),(2,4,5)]),(55,[(3,1,4),(0,1,2)]),(55,[(0,0,2),(0,0,3)]),(55,[(3,1,3),(3,5,4),(3,1,4)]),(55,[(2,2,3),(3,5,0)]),(55,[(0,0,2),(1,5,3)]),(55,[(0,1,2),(3,5,0)]),(64,[(0,1,0),(0,0,3),(2,2,6)]),(64,[(0,0,3),(2,2,5),(2,6,1)]),(55,[(0,1,2),(1,5,3)]),(64,[(0,1,0),(2,4,3),(1,6,5)]),(64,[(0,1,0),(3,5,4),(1,6,3)]),(64,[(3,1,4),(0,0,3),(2,4,6)]),(64,[(0,1,0),(3,5,4),(3,6,3)]),(55,[(0,1,2),(0,1,4)]),(67,[(0,0,3),(3,4,2)]),(55,[(3,1,4),(2,2,3),(1,6,5)]),(55,[(0,2,0),(2,1,5),(0,0,3),(1,6,7)]),(55,[(0,2,0),(0,0,3),(1,1,6)]),(64,[(3,1,0),(3,1,4),(3,6,0)]),(55,[(0,1,2),(1,5,3),(0,0,6),(1,1,7)]),(64,[(0,1,0),(3,1,4),(0,6,0)]),(64,[(0,0,3),(2,4,5),(1,6,1)]),(64,[(0,1,0),(3,5,3),(3,6,4)]),(55,[(0,1,2),(0,0,3),(1,5,6)]),(55,[(3,1,4),(0,0,2)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,4,7)]),(55,[(2,2,3),(3,1,4)]),(64,[(0,1,0),(3,5,4),(2,4,3)]),(64,[(0,3,4),(3,1,4)]),(55,[(3,1,4),(3,5,2)]),(64,[(3,1,3),(3,5,4),(3,1,4)]),(64,[(0,1,0),(3,5,4),(0,4,3)]),(64,[(3,1,4),(3,5,3),(0,4,3)]),(64,[(0,1,0),(3,1,4),(0,0,3),(2,2,7)]),(64,[(3,1,0),(3,1,4),(0,4,3)]),(48,[(3,2,3)]),(64,[(0,1,0),(3,1,4),(0,4,3)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[6,8,12,14,21,22,23,24,28,29,30,31,32,33,36,37,38,40,44,46,48,49,51,52,53,55,57,59,61,63],[0,1,2,3,4,5,7,9,10,11,13,15,16,17,18,19,20,25,26,27,34,35,39,41,42,43,45,47,50,54,56,58,60,62])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[64,0x100,0x1000,0x4000,0x200000,0x400000,0x800000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000,0x100000000,0x200000000,0x1000000000,0x2000000000,0x4000000000,0x10000000000,0x100000000000,0x400000000000,0x1000000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x80000000000000,0x200000000000000,0x800000000000000,0x2000000000000000,0x8000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,0x80,0x200,0x400,0x800,0x2000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x2000000,0x4000000,0x8000000,0x400000000,0x800000000,0x8000000000,0x20000000000,0x40000000000,0x80000000000,0x200000000000,0x800000000000,0x4000000000000,0x40000000000000,0x100000000000000,0x400000000000000,0x1000000000000000,0x4000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 302 302 0x3ffffffff 30 34 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (94,10) else (70,10)) else (bif bt v 9 then (67,10) else (65,10))) else (bif bt v 8 then (bif bt v 9 then (59,10) else (53,10)) else (bif bt v 9 then (47,10) else (46,10)))) else (bif bt v 7 then (bif bt v 8 then (105,9) else (85,9)) else (bif bt v 8 then (69,9) else (66,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (63,9) else (62,9)) else (bif bt v 8 then (61,9) else (60,9))) else (bif bt v 7 then (bif bt v 8 then (58,9) else (57,9)) else (bif bt v 8 then (56,9) else (55,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (50,9) else (49,9)) else (bif bt v 8 then (45,9) else (44,9))) else (bif bt v 7 then (bif bt v 8 then (42,9) else (39,9)) else (bif bt v 8 then (36,9) else (18,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (10,9) else (5,9)) else (48,8)) else (bif bt v 7 then (43,8) else (41,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (40,8) else (38,8)) else (bif bt v 7 then (35,8) else (34,8))) else (bif bt v 6 then (bif bt v 7 then (33,8) else (32,8)) else (bif bt v 7 then (31,8) else (29,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (24,8) else (23,8)) else (bif bt v 7 then (16,8) else (13,8))) else (bif bt v 6 then (bif bt v 7 then (11,8) else (8,8)) else (bif bt v 7 then (7,8) else (6,8)))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65544,7) else (65540,7)) else (bif bt v 6 then (30,7) else (28,7))) else (bif bt v 5 then (bif bt v 6 then (27,7) else (26,7)) else (bif bt v 6 then (25,7) else (22,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (21,7) else (20,7)) else (bif bt v 6 then (19,7) else (17,7))) else (bif bt v 5 then (bif bt v 6 then (15,7) else (14,7)) else (bif bt v 6 then (12,7) else (9,7)))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (4,7) else (3,7)) else (65542,6)) else (bif bt v 5 then (65541,6) else (65538,6))) else (bif bt v 4 then (65539,5) else (65537,5))) else (bif bt v 3 then (65543,4) else (2,4)))) else (bif bt v 1 then (bif bt v 2 then (65536,3) else (1,3)) else (0,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 5 [0x20484218b44a62380a2039422046ca1c059e50b34e0]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 305 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC256 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:5=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 302 302 5 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=5) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0x19c28721c2930e400b3a58c0181842d048030564320881a00c1c24761971c88160801c20020c226480400b49920081932e4800044d31200c700103240b3650b1,0x8e118711b606888d8619622300899c80020c262480400b58920081b12e480004c531201c90010324070a1a79c820e6828821cd015662acf942c426c41c288204,0x18026298900e4e00819202988804e11180a6248072701438700440738446011b0890602cf0859a900211b287088d9679438446ca1669e0237a0b111b297]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 10 305 [0xda51b42d0b46d2b7d85a5]) (by decide+kernel)
def stopd4_1:=stops 28 [0x820c218c2044ca1c93ad1439026c21a798c2d650a6d012618c13610610c68431210c61da0318c203f444ce42d13850e4c05a21312402305ac490040d8880520,0x63180040f3989000083081e69008002261e69008002b6226900801683cd200ff00b4272169e80c634016b0c630b6969863185b4209a98d00a2c318d00a24318d,0x40915c5b470]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 8 308 [0x16d385a0c2d285a5]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC256 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:68=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 302 302 68 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=68) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x2404002064cb0280819326000206bc9960d05131e230a0859ca51308e9e211e30a1ca1365131e25030d31e2513503c54144c788cd018f4002ba98f11818618f4,0x1524822d263a84050da3a800418c0892080032d2481fe0060449033400c08920008997242200044c900638008708012b4c788008985bd21181032e49000c0931,0x4e040392420801a89c20221a89c2d000c11549002618b3c503c016247a0131e2d00043a64c02f53503c46246063d02f463c0c92001840619240017a3]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 32 305 [0x1b5d2ad779f31b42d1b79f32b4ed3b7df32b42d1b4d592af6217333e5af3]) (by decide+kernel)
def stopd5_1:=stops 40 [0x4c61210010e98c2600131469e2002b53184846065c612404008ec3248a08ec31e8008ec35e4914096a63c48ed715a25a3231e80130e59e23030e59e881608ab,0x88c18d0c7a081c013242a0b064c9800785832658002089620022d31e23022c31e82000c54920023b5c72804cb8c24218e00c1c218e0801848438c1004c908708,0xc70018f118e171aa0104cb150e03264440209863c440018f12418e04ec3228272005264c22464c788c71183229183263c44e400c54920018d4c7]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 25 311 [0x1edb78f3b7ae7cd73e63690e5695bcfce58721c2dd7fb]) (by decide+kernel)
def stopd5_2:=stops 40 [0x8f0324831055e0649023462460645023400c78194408d503032281463032e49000c1cd0c9228181ae19140831818f40c9971e2200064c98004d30f10e50098f1,0xa0b6c01819148030309aa282da3031e831c065c8a4018e03228303085844a48a06380c2e2a840181ba228305643044a4831e065c920018f262490063c0c82401,0x2031c01e21fe0131e282f0001a282e00b10047e98f10cd0098f140d00588638014b38431c10014b48431c006c9c23032e3498065c2be7a4019a0322900606988,0x18e0171e2]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 43 307 [0x73e60b98273b99cf04ef030d9b409d606082778186c13bc09d604eb030d590da8704e316de3cca2]) (by decide+kernel)
def stopd5_3:=stops 40 [0xb79ca531503c5414c4788238503248734063d0e140d7924381261d820e143b000aee23c4e061863d00102ae3c40052a63c40041a63c431c02d19e283218e00f1,0xd896050103624c00040d7b12c020e14390e140ab39411cd05105d05311e253108e9e213608e1441426ca623c4a061e23c4e06b94394e145c72880070a24870a0,0x20e0809d820e0d59c80020ce04490400396924001312e4844000989201c90010e10025788f1001310b7a42702065c920038126248080040]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 50 310 [0xc0a46051f730513028d8360a2e04f71af20a3640a2e05130840a1604ff027b8143c0a0e3609ee050b0283b999f05037304ff027b813dc09f63609ee04f314473,0x291813ec0a3e051b028b8145]) (by decide+kernel)
def stopd5_4:=stops 40 [0xeda4a061ce300c8a60618877d11c030ec31223809058624870300d8930c025788f1c018788f1c0236c0f1107044cec9c23004490460b47308b588ea1027b68ea,0xaf62580160298921298877cf11872988f12412988e1c1a311e380a5ec49082c0236112118711b0878e011b2cf0890e011b0859a9808d942c7008dad29e220e09,0x692438103100a4980e0498921c284027288c070a24870a1a99ca20e5ac494600988805211180262480727004387004c46a69082c01036258061c206c49860081,0x46039]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 84 327 [0xae102a98150dcf3e00a6e11c14cc74482a78152c8150c0a5e052b20151c0a7e40a8e053b02a1814fc0a7605370295814cc67c14bc0a56052f2052b02938149c5,0x2b58159c1b056355a0ab6ab6ad057300c155c0ad63a24159c0ab60158c8153c0ac6056f02b58155c0a96054f73055f02a98e8905672056302af8423a24156c0a,0]) (by decide+kernel)
def stopd5_5:=stops 40 [0xf60d728638e2818e61c03418fdb406358204586398408986f9cc1fab4e10e69c203f42248203f6d1cc10320d9cc1fa1261cc2024444ce61c9c058e02d1381124,0x9312409b41f25c9680c6b0a6880011241890818e6852000441a1345011068417a10e60bd0813a73420c325c2060ab39bb0828730ed050c709b1c50c741d2853,0x200930ea16b0c57380930ce8412619c11a12619d08234219c2d63796a8be0020dd04490400756924741032e49003a]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 16 348 [0x4d4a38daeca6dd942d2937410da5]) (by decide+kernel)
def stopd5_6:=stops 40 [0x4d880851060410a121a0a5ae50a70830850e6085261cda022e31c400d0110605a020641826c40008830816b2b84001133b0221095c2d610ae16b9857043530ea,0x286b14243646a82284866a84dad4943c426c23ca18e5aa3b96a9425c23c06831c016a92f38404289208b450e60850d3ce611a021441b4040ab31c10c78428828,0x431e50d518f28216728c7944233c4d5c63ca1e25042cd64e618f286b27a1aa9410b398d5cd54a1e411fa0a18e13631a4b84d88]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 23 352 [0x285a50681d0b77e85d2b513a56a474bbf48e95a95d1b4a1685a76fb]) (by decide+kernel)
def stopd5_7:=stops 40 [0x8411a00220ca0d6c31cca035c20641820c20639800b594ee022e31c4007011068420004419094784004491b0f08008924e1050f411a0a1ada02ac9718f28c8d5,0x418a2c30449cd082065c83420012620c84e1031cd0a0040c8340081ba20c51218224e684a0205fa0c11a31210320c6ba11a002065102340049883046a8081906,0xc49000b586399404987308fc00819042d38018c681a020641a0040d310616d8010320d0020613541847e0040c92380819720c01c049883407010320d0020609d,0x6c0024]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 59 358 [0x61b42fafa701e796c2d2b455c4364a5bab6ad12a1725b285a5574292132ae9099416946d1211220b4af68bda2f685a5]) (by decide+kernel)
def stopd5_8:=stops 40 [0x86280089208f86280089221486680089216b840c73040cb8d244802065c913608197248d80040c69600830930e6002d610e6002d730e60010d4c489000093122,0x8308914e100021a58104e100022c0d8004184490400113396700b472a1687f80089207f8042b398021594e1061281cc51e18b0000451047c31600008a2147,0x48200040f348270800103cd609c2000ad84580400113392708002269208001044d249c2005a49000442139a70009692410010bc22481061171cc0020c21a4890,0x218841844927000931249c0020c22]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 35 354 [0x1c5de2e82e58171c0b9605c702dd8170c0b7e05c302df8165c65d05bb00b26068c9d947cc47cc16dc2311f347c5d059b149c9]) (by decide+kernel)
def stopd5_9:=stops 40 [0x898799d42056c44cea11683ccea102b768ea1048e48a75085ab2a90080f5088520101039d0a1086fe0ea0931086a75084332b90cc6b4ae19108b8e610005ace6,0x45863987041863987380ab31dc05592e6c23831cc39c6e0c830468e0c670e0d70c6708008767a00785831afac1384005492084390072c218925c705e8639840,0x148860ab39a00e0c631216d0c6b0e70182ad061ce03044a0c5b2e031ac39c0d786419c2d686358b65e0639894078190608d1c00320c38006b864187]
set_option maxHeartbeats 0 in
theorem stopl5_9:stopL5 stopd5_9:=stopg5 (stoph 31 366 [0x14f6e9c079e1274173d6c4173c6c93a49d3686dbb37cc8ba5f6ad19512544a3]) (by decide+kernel)
def stopd5_10:=stops 40 [0x87e4b8800b5e7a2218fc8823788acc2ba108786721f8be010f4a743d1be10c692e5ba2e65896e821733c440e001e690881c009252180383055a0c5b6182ace6,0xb8b6f425c73c22497802b218c79c2003c49047e03c0c82ad8c00c63862c078190670f1718e200387883421001e20c6ba11a01e20a18a11a01e20c11a11e00c70,0x8f862c00c8a062e80c6b68984b8628b6863585b44d4978049618c70c58019920d00308598e11ee02acc78011e18c7841064]
set_option maxHeartbeats 0 in
theorem stopl5_10:stopL5 stopd5_10:=stopg5 (stoph 29 314 [0x6c15ec0b0e05d302e78169c0ba6374e6ca6c360b362f3466d486cda9046c4ddb]) (by decide+kernel)
def stopd5_11:=stops 27 [0x7a07f805b73c4744454a700882538438a796d0078c2acc70cd00b6a7888a865c734e0830c7a0800183cd300022b30e60e500b6678862c01c190628f0c5801914,0x53c42ca718f14f2d423c53ca714f5b92d401b1a249e20110cb6001e730f1001061e67888193001e690ce10005d524100111cf40088a3627a4e003627a4e1027e,0]
set_option maxHeartbeats 0 in
theorem stopl5_11:stopL5 stopd5_11:=stopg5 (stoph 16 369 [0x51179a3e66f990723cc361b]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++(stopd5_1++stopd5_2))++(stopd5_3++(stopd5_4++stopd5_5)))++((stopd5_6++(stopd5_7++stopd5_8))++(stopd5_9++(stopd5_10++stopd5_11))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 (LA stopl5_1 stopl5_2)) (LA stopl5_3 (LA stopl5_4 stopl5_5))) (LA (LA stopl5_6 (LA stopl5_7 stopl5_8)) (LA stopl5_9 (LA stopl5_10 stopl5_11))))
def stop_x_5:=toC256 stop_d_5
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_5:467=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 302 302 467 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=467) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0xb119a0a1ea30a08e9ea13630a1ea30a0619ea30a503d540c287a802898f1185031e8006683d46045c768800302258018263c400c6019340030574f5003030cf5,0x8b20708018112500304acf5003020b7a4a002b460449410008992100113504c40280899310110226484100181032c8a06040c9a0008193260006040d79642898,0xd000c8c9a3400315248d000c5496081968ee6c206044b04044c75063842ac4050843a800c08b9259c08004494400181124100800c0]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 154 305 [0x5bb696f45467ce60688e192836a2836eda828559f1081688349441695a96adbec1d4cfb5bec0b9f2a5a168da8b9f2a06de1695b6f06156bc5005a36f43696de5,0x2288c2d1b4ed7b44af683f32a5b36ebead7a0cda9466ead29b3229694189b13cd1f328ebd2d5b51f328a341cd3ec5b554102f3db57311479a]) (by decide+kernel)
def stopd6_1:=stops 40 [0x3d48f400c3d5a001810e9a05e8ca07a80189187ac80098f168013504c5a005099310017a98f190006064d1a281819340bd1818f4680063c0cb2000bd182934,0x7a8044b187a84c804c7884c80181934183965ece05c8eb046a255b605c862520b90c3c848201c8624202272189080e43032600390c14982078f60060c59eb3a4,0xa13184c40444c6121040060630b2281818c26800606bc61645025a30f50025a98f118b8c1da0220c14616400323184d000968c149a0018396]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 147 332 [0x6d02b44a224522321ea15144643d4290e6bdd90e10e5688da20304ed4b5152dd758edeb6bb11e928816de15a51144b79519940dbf5e16a39263416ebca1697da,0x416ada5bc430e1502964e5baf2a3872a875ec8ba16892892a06de43961c2d87285a36dbdd892c946dfaf2a430c]) (by decide+kernel)
def stopd6_2:=stops 40 [0x89134103151dc18e60ab0c70460eb0e30498eb00317184967020061250e30400624a1c20061849400c087309a001851a7a800ad1861250401318484026314131,0x62a06160c9a002c1932600063c2c1964017931e200606b9ea0063cbc92a088f6012263c400c481934003022cf500304d4f5181165e8018a9224b380243d44001,0x2070509d63802269ca3800c4892881c00624a0130579c2380263847004c78800cf4c7880181bf2600060d99ea00b26a09880505932]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 123 356 [0x9dbf985a281b45d85e636a772635ec79eb83cc2d01f30b79a27252b44ed24ea5a49d1b66d21ca81a24e833b52de7e6b6f3b5af6c3f34d24ad6fb117ed5cfec45,0x6ce60c38a4e290b523994409d8b9fcf5c1e620b6a730b52392bb02d11455bc43]) (by decide+kernel)
def stopd6_3:=stops 40 [0x7445400c1593d4646e87a8018e0522a0800c5492808831524a015263c400c5419340030634f5003081cf500a85264c440508a3e84001829341514c58881c98eb,0x2052e462e347c89c8018293401105264c400c702832a8005064c98c41918f5011931e2323063d06460c7a801836a7a808c2932623230a0c9a00e898f10031c,0x6e89931040063c49403c4c78801836e7a80185267a80781932620035e4c988c71b8326833706e89a0013b4c788c13b0c7a]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 121 370 [0xd18c2d4aa20a6c5e5bc2d4b52281682853cc6d2b4b7a0b4a36880f3b7a029b2f306df55cd05bd5bf9a356fb7f39b7995544802d1e60da0bdae6ade8ccdbdad45,0xb7adab9a280ab78f3b7f367115689cdf3bcc51259]) (by decide+kernel)
def stopd6_4:=stops 40 [0x6061354d000c781af2c83032e3d4400181934003261ea1ca0061ea080064c98a80c98f104006384540384c7880182167a8018e05c5315031c064540380c9931,0x64d140c0c17e9a0018f0305fac811a0060645023400c0c9a14a801819340a3040060659028d40c0c9a00365181930503035e4d028c00c0d7964003035c32680,0xc5300031c061715c0606e81129a0018e037455000c1590c9a0c8c1ba2680063c0d5964040063c0cb22818f0326831e0608949000c1b70c9a0018526193418f0a,0x60610b4d06381af0c9a0018185]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 155 380 [0x88749dd76438da943bed1875529318da8dd8aeb5a8b8c1b54da56c5741103b537caa2ba25b7887be650eb613a056822dbc4602b9a7616deb9c3dbc2d45116f45,0x2899d06ccbab9e0ca99c79e3694f3a69d29d74468cba98c9514baea117dda745624456bc750daf5d4b51418aa4975e572eaab263d7ae756bcb0e99d46]) (by decide+kernel)
def stopd6_5:=stops 40 [0x2003031a5c000615f3d01000c2be9a00181a62681ca006064d200c0c6a401818f40041218f40030314ca6800614b864d010018e032a8a06380c8a0c701822534,0xe2002b531e22720131e218e0061e218e0800c4c41004c2969096f804c7882001b299210037698f1003030dca68006126864d06065c7a02181972680060634980,0x58531e2032263c40265c788200997262200263c44020099310c70058863820078870804c78800874c78c00098d1800131e24160131a20130b79]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 235 307 [0x3d1c19dc33f3cdb7c19cc33f3c18fc2061708d831be0cde066b03338198c0c76a88180cae360c960b4197c0c6ee788e0cb6d7a3064f73c368d83298198c195c5,0x8102c7840d160068773422de080bcea87ecd40683033daa73c067f730e7d40683033fb9e8d885bc0d0d80cf6e6811e7832d8d83218188cdf067773c19ccdf17,0x1ea9cc1a7ced00355840ae62b783538169c0a1e0180c840a0cba0d46105a373069f20166dcc1a6c240b982cb8151c846f834baa080349ade80141c080fd9068f,0xaa20416ac0a2e06130df5539830581acc22de0351848172c0c16106af5bc144c0c]) (by decide+kernel)
def stopd6_6:=stops 40 [0x2016f4f50ff0030f50030454f500308fcf50ad18b8f50015a3093d310015ab767a86680187ac418b8f52e10030f50400824e50110824e50400a6ce50110a6ce5,0x8638a595618e0852ceb0c70d92acd9c41760060529ea00814b1003171a4c400568c3498820040a78805c2be7a800ad15f3d67003478ce0400d2620020c61ea1c,0x70574bd116ac1dc3970cab11ead1dc0113cb51cb82558a08de9562050401ce282b7e55b62052e506431cbb1018e5d]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 128 326 [0x3835b9149e64bdbe0ce619f88b3a14225fcf0673041abc0a4e061708820d362f305572068f1be6cfcf39b3a142083458bcf5d63b788121c39e21f2a1c39fcf47,0x23710421ff3ce836a1d0401a2920353b980d3ee60d061067f00cf6179dd20d6635c4e7833b8106b70f3c79a112]) (by decide+kernel)
def stopd6_7:=stops 40 [0x39a0f50070a5e494e045c768800702258704acbd04702064b0e040d792c0470a1da70a5e3b404438c12500c311e200e300c9a00382ba7a80381867a9c6018fc,0x3400103624c001c081af2c808e14394a622c4e68287a9c2823a7a84d9c287a9c281867a9c2978e50400e14494e14a07aa83850f58870a1ca00a623c4e140c7a0,0x1c08b9251000e0449001c12b3d401c082de92820013124200262a098805013126202204c49082007020659141c0819]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 182 430 [0x339940b9f2e5a738b4287356a4bcca7686c6de6b995a6cbcccf973e540dbca16ada368db6f06171940b4985a9f11b5529265c6a8c949a00b46de631b4b6f2e31,0x2db3ec5b554102f326eae6228f34b49ba5bd1519f3981a25a24a369b24e941b4bba6c28559f108168c6c9483a630a036a5a5e7968da56a5ab6fbe60ea67eed2f,0x2b5ed2ae9169b8b4aaf4895a5ab4a3a76a5a55d4]) (by decide+kernel)
def stopd6_8:=stops 40 [0x77cddc0c311e33841c0896083968ee118021cc202623a87242156204f421d408e0f299a8841c08960238202668238202769c1011953b441c08412404706ace5,0x10efa638061c2624c7012084c490e0081b126180a623c7008d843c441c13d08946038c077d15c030e71822b80904e3049701c601934c0704acf5c07030cf538c,0x301c081af2c80b01c28929c283be7a8c39c287a9209c2872e039a0f5c070a5e494e042013b446038112c10702624a0724e043a4160098921c013]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 201 463 [0x67ba8828f5a5a896e7cf614452ad4173e15146d2b42d3b4a1db8d73a96adab9df7ec2af61b8da506d2b4ed15bda050a6fded12bda0fccbcc2de65158168d42ab,0xb01d64e482e9382ea7c37184e95a252b41f9a1929f615aaa08b685e75692752dbcc459d5ccad26eb5a5dd57695022126e9b1ad5cccf850a91274d88a369267cf,0x156c374c6cb497980ead2bf743756f35ceed365bb79d4cfe5a0c7eee301ed]) (by decide+kernel)
def stopd6_9:=stops 40 [0x8242960e49c2e4160c47888de22c700ac478883968ec7c20e044b083c41c089608381083524c0702100a4a2301c0892603810d4d250580e040cb20c39c081934,0xc107e840c93228840c7b07e840d79260fd5c52dc3f430cb79c20244224c20246d1cc8840488449840421339845a1533b84301533b84108da3b845a1213b1f080,0x6b8439c004481926001022ce7089031dc1022caf1168ae9c20206fa4c22d06f9cc884040df4983f4220d9ce203f421cc1fa2565b87e845c739]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 114 430 [0xe303e581dec9f0dc1d0c2ba80e7e153e41f1c0fbe07d700fb6360fb607e700c0753083e181f8c0e1607d303dd81f3ca7c83ef81edc6c1b4c0fb601ecc0eee29b,0x77fbf469f0dc201c0ffe07fb2b53e41fdc0fe607f30401807ff083fd94f907f71b07f306f5e1b83a981fbc00e9e56ac13704603f595442007eb73409d8812b07,0x202c3bf080b6fc]) (by decide+kernel)
def stopd6_10:=stops 40 [0xf62978e71c00a1ce6d250b7ed10a1cfd8a063dbb00d06b840ab2bc7040c77760410321c38a15e3981039fb026041071c0181cfd8100608389fd02dd4042c1926,0x604126100023049840cb843b840e0073f61010824c0020559cfd840008930e0010324dd81000819463690818f61c50a7ec38a1cfd811439fb68286bf609b286b,0x30c316e01d0ae9ea08004601946d0c0a1ae136c0a1ae1360181ae2ba50b70818618f60411806438404]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 55 515 [0xdb92dbbae8adaf72169bdf8da55b59e6f7f6c37cc1b4ad15b42df7cd6d2fb416a1b4145b636fb27bf2fb3c9efed8bc782]) (by decide+kernel)
def stopd6_11:=stops 40 [0x7c80818ee242021049894808412624200044989480011266800204ea4cd000b1844989000bd0893081232b840c5dcae002ef40e700a05dce7177a057c200c0d7,0x4d1010ee442240443800418b39c5364000892889000224c47a0021ced079c0044982f425039c00c48439e40008192668a02064982f420639a134001126083165,0xa04e96e2c650b7245031ec4806835c90a287b008824673804532dd14c7f1c24640e71c0048ce710106fcea1551010ea1]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 58 524 [0x1cd75a16dbfb4a91a3069f5627c2d37e0c2d065e7cd2d0b79db0b46ddf85a56a2a3b4ad17d797d9bfb6c5cefd1a30b79efcbbf1185]) (by decide+kernel)
def stopd6_12:=stops 40 [0x1c00e7006d65b805c92dc36c04439c36c0063d8dac7f0db0c5f06da4207386d8048738028b2dc909c8008930b1840c7b121c50e72883e5b92d050d72413650d7,0x3d543a287ae81450d709b1450d7286d65bc40918e7091831ed18a16e53a16e51200b710105104984000829261012a10ee0db0440e70db1c40e70db0400e70db,0xe84acf50401d040cb2287410326801d040d796475a0a1eae8a08e9ea136e8a1eae8a0619eae8a5]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 36 532 [0xae587290e2e60ea2bf319ce66cda42425cc3616dda36e5a5]) (by decide+kernel)
def stopd6_13:=stops 40 [0x46840c771ad862b835c2063b82061353b84040c7704985788285f1410b2bf408e93e11e50af09b0c327c404287708b41e277087568ee00e822e494400741124,0x5c0824c3b8206987707282087704985f072842f813808190e081842cee08f0818ee28b0c5f0f4840c77420410321c51218be0817e13a77420817e77046840c67,0x804000895361000225802d15e40637840c37277020818d254801040c9536041032581261]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 94 535 [0x329dffbdffb1b4addf977eb0cdb4527bf4df4a2adf8da0bab942d2ddb172efed88efe3d989df9456ae3c2d571e7345175a1d8f65a77e8c6d2b51ced3b4aec065,0xed4fabd3514ae7b4a2b5619476b892aa249d4f275ed6b5]) (by decide+kernel)
def stopd6_14:=stops 40 [0x74c3b8294215e1171289dc5ae10af08b8d1d68022e3adb0008692908bae1dc0864421dc2024c3b820c215d384000896080168ee0012d1dc2022e3b840008692a,0x8c784287a84d82085107085090cf50d70850e7085171ce200042893095942dcdb4a16e10a0b79ce082140c930201a0220fa02063d826c100088384281af24c11,0x51a0a1ae00a0859ce03408e9ae11e00a1ce1365281ae136a0a1ae1360030cd71010a1cc10a0559ce0b4042883]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 119 545 [0x8b3a115eb6115670a4229c11463ae84518f3bb9db6e14844f8def76deff7e8dfefc2d57e46d15924dfefd6494c2467e4226d0c4b653e2112e562e112647bf2ab,0x119630ee174231c114608c36bf3e117608bf197723a822ec2cfebcdbb9dd34ee87422ace748457822dc115e08b32d2e84538227dbf463cd6a74d3a71ddae8451,0x5611be08db2b08df1b59f08db046b8bba11a6bee8119608bf04578233c2e6ff03a118e2cea08af045b8230c]) (by decide+kernel)
def stopd6_15:=stops 40 [0x6be8281866b86188e96e36e50b7455285b86b942dcdbca16e38250b728b8b71000a1ec1c25281ce4a65281ce10e50b71e7285bb8285bc2285be80c5be82940d7,0x3593d8d574143db408e96fa0a08e9ae11e50a708f2823a739299411d39c26ca3235c26c11435ca12196a1365090cf509bd05b84d9411d35c26c30cb709b28186,0x2d050d72821653e82821673ae5e82873e828846799abe828798c7942d463f4143d7414]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 96 307 [0x8483b5f9f08e704818238c02718240c11d657cc23adcc23dc11fe08f3047d823dc11e6167f5e11de08eb04738238dcf9893c50bf339f35733f9f083304278b9f,0x491824bc1256013acaf99d73cc247c1226090b735733e5b3ae4091b33abf319c245c120e0927049191afcf848f8091b048b8090f67c244c0c090f5b090b2b]) (by decide+kernel)
def stopd6_16:=stops 40 [0x5c73880010324c0024c39c100701107840800441e128086bb6040026e59078400439878410008931418d2dd73ca16ed8a16a20a16c502acb75cd285be828c8d7,0x4103044a4c10374089498a240063d94040c17e93000817e13a934200102fd2608d0010320c11a0020649801ad863994040d7926001ae10324c00206135498206,0x8010318d002063981007010328ca1c040c8b3808182252600103085a4c10304484ea4c11e002064980145863d87a40040c9342040020651a1280819168]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 148 585 [0x88a368bebed962ba5dfdb28085a22d17477eacca27256db295a76efc569944e7da7c64a9f092a7eec2744d83436efc28832edbcc59d5ebc10f796f304a731565,0x1fbf7ec1735e0cb509c2b4ed8b66d172d9540d28a6d5c73e6d14d942daeed774defca22c0328b9f3696e7c37ecd8da5450b52d94eb5b39ddf952d98e955c2]) (by decide+kernel)
def stopd6_17:=stops 40 [0x40cb13604002065900049873020012624c00206989307282001126081971ec0024c3d83940043d94040d592604a02064994040c5c693280ad08192636d0818f6,0x4a18a0021cc18b00004498011f8439c020e8439c33400439833400439cb8400439c010194e002061b94987042063d82065c73020819724c080040c6962400800,0x1fe0021ce1fe0025049802e896e2561865b8800a0224ca058421cea022e39c33402808932812b2dc47e0000882862c00011062d38000c711f800022]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 144 622 [0xa50b46d5fe4ad4ae52b535adb49535b0c4fb4b6bda181d94e88af93ae95777e560e58b9f7bff6c3c96adfb57e961a4e3a5dfb6326c84255b105a30dcdb11509b,0x8ba2060da49d8824366fc19428388e9ea1b022ea063696751bf0a0e230655d1ddf8591a447cf9a6928f98883664769c2ce4a3a65d55658092279b6955960277b,0x39a753ed11751174]) (by decide+kernel)
def stopd6_18:=stops 40 [0x100022e498400086922402000448a708040022c8d84000892000830873ce1000224a02d14e2005a39db080011250010610f69c200044d04000941260ff0010e6,0x8d246800045c91b60011724ad800434908008bae24c0800c8844984000931260010610e6100020c224d384000892080168e60012d1cc20004b49302001061126,0x4041013b845a207304b440e6101081a489008084122b440a71035610e60010954f6001174c49800528439c0045c4a293002d708738008b]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 181 642 [0x83285bbf06d2b59795b4bbf130e941b5588f9b89261d2836ab11ae7ed1c2f301c9674a23e6c9de6c8ca79273285a2e232a34ee79c2928c46ddd3b77e164e92f3,0x8377640b77eeec977e91d6c24ad253a2530ea3742afeeeb7447bf68e4c9944eb4723690a490a4fbf614197d85a56da74bb90aaceee88c5c28232d874b99465fc,0x19522357511827356856028c115997209bdfb532d8cfdbbf405bbf40eeff6ba85d0543aec4a2754bb1dcf346eaa7588948e]) (by decide+kernel)
def stopd6_19:=stops 40 [0x41aa77080835a7722b842b8405ada3b820d695c804043c85080b90875080a708752e98de890080885221010d2548900808950808102771b88ca95e2ca10204ee,0xd254f900808953eb457a0041039d0b041039ee21c201040e74384040e73b840409f3b84041c53b874c404f09508b5e0ee093101070d2a0931168ee106e65708b,0xb468ab4168ab402024a4290020f50885820f509710e10083d4221c203d421dc8b237be40202214f845a3b9f04b4773e1010]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 69 667 [0x235608ea2158edc85a2ef485a9e392efcdfebc02d076a45631eeec85a9e292eff7e3bf12a7ca6f53d8a1a1d5923c184321bab31e238f]) (by decide+kernel)
def stopd6_20:=stops 40 [0xc25a3aa704b477080848a750824708750842f087720106ea754e1010d25482708089508b468ea1168d1dc8045a3a9008b477081132bc916d15648f68ab9d68af,0xc202079a542056c21d53840ad844a8408995d3840899dc2020899dc22d0e19dc3a622d1dd3845a3b84122da3a84122da3b84123da3a84123da3b82122da3a891,0xbd09d2dda0e0019262417a18f624d003c499a0e0c770845b0877085d52b8421a95c210dcae10103ccea9]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 111 644 [0x24dc2a4c151e0a3f10c2a2c8c2a2c0151646151615a34f89f4051b9183560d19b88c28cc8d0389f0a2323e63164c30a1f23469f15a30a8745929f372a31186e5,0xf0e854f9054fb997d1bf0dfab029dc9f068dc29ec27c0295c215260a53054d8dc185478dc293c152e861496c0e8230a9b054b93e148e0a431092454a32c]) (by decide+kernel)
def stopd6_21:=stops 40 [0x80ce70bd7818e70040618e715518b2ec80c315e17b18b70017aa8e710db4579214d900115903801ce3801bb9ce2f2d07004949481c01076811e00e71c002f4e7,0xe491a2c84f95e2aa0062cf314d003167a8a6801bf3c45344003d5a0011539da0f18039c2f421cb71890c5baeb802de148006bc268a0d78417a5bc800f0e700f0,0x10332558cc829465be19904658cc823c65b605c8f21288664119688402e4858cc8220718cc820071b60403924220100]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 75 679 [0x608e238cc13521d1ce528a79666a0853cc123521e60954255094f14f051c186f992d2a9ca774497956642d0b67e4c4a0b499929333cc156655a914f56e79c365,0x711927cd45]) (by decide+kernel)
def stopd6_22:=stops 40 [0x70ab30578e0c60ee1c25a57801b3307380203bc738008b3073845982bc346d15625f68ab0c3965bc2099006b84c8e207384c8e0073825db2ac665215609764ab,0xe817183ac38d715e203183b8c4c2bc38c1007492c48c60e70036a60e712d8c5b800ab30738bc8e00612508f0060e7006f260e71c0031849870012d39c58c4b4b,0xf1803073866803073865c60e7100031849801898738f4803073c20400c20f0941835c294c15]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 75 346 [0x14e26f982c591aa741e477fbf173a493cfce26c21ac8ca7571dfefc5cea9cd82b9869cda7bccca9e75ce26e9cd8d389b112a74a9d20a07234659f90eac4f83a3]) (by decide+kernel)
def stopd6_23:=stops 40 [0x5e2027cc1dc0977caf045ca55822e53c65800a53073a000b8c246d802e3092b60068c2420020cc1cf384003092b61000c24a1c60171ce1fe00c1cebba1c200e7,0x100022cf6101165f4e10a8ee10a881cc2002a39840054770800a8e71000494f508b2c18f600a8b064995160c77002d30f60010658f69c200164d0b4c2f8421c9,0xa822ce754116578008b0d13cc22c344bb0025e116798978459760049422cf50024a1a278801250d13e6708009134]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 60 681 [0x45c39170a418f30b79ca321688f9cfc2dbd1cff9a7b21cca79dfefc8ea77e16efe5e739468ea4e735dd4653a321d1c1efc5194dc7328f9abf3]) (by decide+kernel)
def stopd6_24:=stops 40 [0x7960c770ac960c77287458326801d3c2c19648c5831ed1af16e2c65831ec48006b9ae8ba5831ec380160c930e2c18ee004aa58f6840121ae11618b700e822cf5,0x1ec5832e3d83940163d94382c191608f0058324d094160c8b001592c192650f0b06499e16281926005cef0b0659028d4160c93425058d7001aef0e70e52c5f04,0x45fd86b80d8bc26ba2fec27c76c20638e01b0c7103802c498ba470039e306796e0045d71ce22eb8af6c03f1e2382583]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 24 365 [0x20da0d8a35291f942155e1095724fe610162a7d4d7]) (by decide+kernel)
def stopd6_25:=stops 40 [0xc73823c7380c67881c01d24a2070a2093081c00524c210ecbe9c2002c4d04004613d833d716e2000679ec2033cbe37dd840f6006fbb0f6d86f640f601b0decf6,0x61353b87380c670e7018de705d618de1cf031dc38305f9dc49e05f9dc4823431bc8c618be0a31c18ee1c1af1dc4835c31bc392063b840e0c770e98579488e2b,0x3b706398938dc191680382accf1c14a578e08b2be005593e38b6c31dc3834c3b8a447063b87]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 85 684 [0x1d850da0b41453684f745f6793dfefc2d2fa434e3697e9c498aa53d1328be8be221697d47945a434e1682297e9c268bf4f7e229d047a2fae70b4a9e1b]) (by decide+kernel)
def stopd6_26:=stops 40 [0x26103800649870098739488e0073860ab2dc70070638e00e0d700e0bacd71c01c0641c58dc0635c700dcbc6931b08e01b9261c0372449840e01b9263611c00e7,0x82eb0c8b127035e19161c01e0649893c0c112930e00182fd262401e05fa4c4823400645918c0063d828c7000c930e001af24c48006b864587060ab39c7004819,0x245c200d71c182ace61c00b6c324c3800698931488e0019261c00309aa4c3830559ec3830449cc5b218b6250031ac380380c830e00e0322c49c0608945803]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 166 688 [0x6d05abd94f26fd9b459c89bb63ec2d5f6efcb6d0aa73682d450a9913656969c368acf37cf7e845739b453c9b1b4a287a86d14da1b4368da0d86c2da70d86c365,0xa8b68da5681da5368bc929772cf37bfdfd5bb69b42554e6d55b76d389b36239e76ab6216822ea6a73d25a4f6ded0428f69ce796c4ab92b5a094415b4e6da]) (by decide+kernel)
def stopd6_27:=stops 40 [0x3800529ce3833401ce3801249c23800749ca3800459ce3800419cf3840e00928bc881c012580002acd71c00924f11791000f50ff08f0073c01c00c71c27200e7,0x8cd8078192619b7818ee2ddf85c96e82f87c821731433c579450cb117314286788a88a19622070799d62070ad9d62071249d62071bf9d6386b4af80380055a0e,0xa74a70053a578815b147d4e10005268200463d84462f80064653d8323297c0051759ae0236c35c06ce86bc6d84f]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 81 703 [0x55d416364162e0340b1b058b902034482c4c6e161ee66c2c2c23cf5ce21be68e6161e173103cfbb451bdfe5a82c4dce5098be42c3dcc44154e61be74f50d8152,0x1199a6de]) (by decide+kernel)
def stopd6_28:=stops 40 [0x85515ea9715e01d0c69eb1154639c746316e3a2a8a7003a2a8e71d15457800eb8c7b075c62f919e316e20b1231ce20a006d4e7105001167388284595e53a40a7,0x462ed3d8a7c01039ce1ef18be8d70be1b52ef2bd1a6313f18bb4be29f2072be23a8c7aba8c18f5002c2a8e700a971cf0002a31c4e402a39e100546b8c6862dc5,0x4e6316ee230635e1460c6bbc8c5bc48c36a73801b52ef39d1a404635ca7e24639c0]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 21 711 [0x12a526c2d450b4b0e0bd312a94a30b55492aa5e41]) (by decide+kernel)
def stopd6_29:=stops 40 [0xf8426a4f807414a7a80083747a87f80747a86680747aba0cb8f51001d064d003a987a87280747aa874e0322a017a451aebce00b71618c5b800f78c7b008d70f6,0xbc31423431bc11b309f08d7847846bc0c6784684e93f082349f1014618ee0a3985785184795f08a549f0a31e92be10518233c7346f1cdbc578e6862bc35c2749,0x210ac93ef03ac31dcf06e4af10f031dcf2615f0813c33e10db93e11e17e578e6bc2]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 55 533 [0x478597b9efc4682cbd1e82aed1e10e68f057c78437869efc453af7f7a616560b2b54d7d7086373f373a79951edf0fcca854d935e1d2]) (by decide+kernel)
def stopd6_30:=stops 40 [0x2031f814b30be3530bb4130bb0e5345da00e52ec4380c6f38984f8e7b827c23c6cc31dc11ee08f08f7018cf08f9857c21018de85309f1cf17c73fa13e39e189f,0xbb401165d852dc2f80074dc3f022ee17cd8644bd1014a5f08001d27e001b12f9b09f97a204fcbe1b32f32bcbc4454af6c18d1f2d835c3f0406347d201018fa6c,0x455715e14a4a25f0529a2ed0052976003a4d1f211668]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 57 541 [0x23c2ccc1676127d21b8a7d3a8859b82cdc2f98c7d3ac534c6985998221c258a4220c218f2a0b2b53aa7411e96fe3d20b2f1445faa]) (by decide+kernel)
def stopd6_31:=stops 40 [0x3a6bc20026a6bce100372682002f59ecd8400dc9a2128f0803d5b0f0803d5c09d8635c23f70639e109d8635e16ee86b950cc2f8294454af0a546b2ec294d8cbb,0x1800c93051809873af7802dc28c23c01cf08a5401ae1463d200e78414608020f0828d41aebda00b784a2f1ae00734a70039b78e70039a18e7501ae18d7001ae1,0x468c48635cd7423400645431423400645823404c35c23403c31c23403c0c83846a80c6b8468009d35e10468035c23403c39c28c32e39c405]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 82 716 [0x169650a41eaea87282d1c24767fd9d37f4f3cca8928c79efcaae736a7fcfcf4b490e854591f0ea8d2b985a182d0c6c2cfc879fe77fbaa949b46cda0b3b14d797,0x1e4ea83291d2969e6e885a78b3b4b485a5ba3a168e15702d3c02]) (by decide+kernel)
def stopd6_32:=stops 40 [0xc9cef032e39c40078192600f261cf01e0631e03c0c73a0abc0c73807818d7d310401c3c41e10200f10784a1e1af0800db9ae11e002fce784a02fcd70039af0e7,0xdd0d785d0224d70039e4b801cfe86b801cf0c6b8ac8608939e10015935e146e86b805f178738800f0e61001e1ce01e1af9e200b9c6dcf500f03ac324c01e0d,0x23c0380c838478098738478608939c23c03835c1005f335e108006bc20cb8d7842000645a100986ba13862de1400c6bc]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 121 680 [0x5bc79dbd18995642d6c16ae0b532be68ccefc460c2d9c1385b18416be46a440b96d056f91b947240aaf09cc2d6ca499416ae926505a989c944e485a394d74a81,0x1b0b7f734158e1416f6b2ec774db99282d4d21d105bdaa4974da6f929d372dd45a42ddc16de105b982c7c16e61366d22f216de0b1f016d69d2447cd1f34b6405,0xdadf85a38da1]) (by decide+kernel)
def stopd6_33:=stops 40 [0x31ae1842c224e750e030b8a26a0bd5c0644d412bb80c8a92b8d7863d4012b861714c600609d35dc04484e9ae0073dc1ae11e182ace708f00366192608f00e0c7,0x986b8b6c00c6bc00c26a6bc00cc8c711f8018f50c58018f616d0c5bb85c4b8800e0d7004ae2e2788e0b80c6bb80cb8d71001c06458038986bb80c112c90780e0,0xa11bc31eca11b431eca06e4b75029e5ba80c7027b066a80c7b28985ba81912dc92c30449ce23f0031aa18b0031ad0340635e006]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 174 736 [0x19470e8da6ffb754b9bb51cfd3d65bf1d445d3616ab8dffaea9925b53642f3536573d1b46d33d5b2beba6c6d20a94b57bb4e1b46ac9b0b46de74e6d1450f50da,0x16b55d37cbedd52e66e90b7e3aa6495ad172479437c45f6ea97216fc754c92c5aae85d7f4e03686d08229bf6e850366346ea95296d6528c90958a49fa7c87289,0xc696337f1d48dd3bda0834df456fd741722e86d5ba57b418dff6ad885a569074]) (by decide+kernel)
def stopd6_34:=stops 40 [0x85b800a5987b003530f3400261e6d804c3d420c316e1ca017d4f50e50068f3401ca00f36c1ca00f5501ee18f6501d618f65049a5ba80d70f610a031ec1caa0b7,0x8f60a50cb8f613f5c5b865c68f3401971e6d832e3d5b000c69310cbae1ecd8006b89a080830c7b4e100032682032e3d84000c693240200064c9b080019340839,0x4290cd007a866ae2dc33401279e68e619a00f30cd007067a88fc00151056c08007ca4a8e20801ce4aa18b72a10cb]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 104 747 [0xeeea7f33c3ab9fcd1a786c3f1bb742d7de4dbef27be78c93a6d73d3f9d3c613564f3363ce259eeef5a5f2ea118be7d3a08fb750a12625669db4b3f9f89b58cda,0x365e8ef33673f9957cf32369e6ec4710cf9dd39366cb4e6e5094f1eaeaa329fd9de7a79b]) (by decide+kernel)
def stopd6_35:=stops 40 [0x11180017dcd50c58038020e51e18b00022a23e18b00022a23e00bdcf10c51c00e728f0c5007a862c000c90711f0c5007a8023f2db39c01c19279e219a3c600e7,0x99ce3a210e5b80115ac739788011539c21c634b70010e70e7b07f800873d894c008a9ce0021cbb4f60010e8ea7b280a52dc78c2aca711f8000bdd1138511f800,0xf2d4409f96cd8009f9ea20009f9ecd8012c9e285a1fe00f54770ff007a841d02dc53e816e1fe00a8cf60010e1ee7b000eb0873d80043dc3d84000873d800d997,0x3613]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 86 636 [0x85e582f2dcc2f3c17a60bd305e7b985e5aa05e38da11c07284ca1273dd89e85f9e1b0bab06c4f285d383627942e8c8e0c361b13ca1b0b8b214f2a4673f9a0df3,0x87302f6cec43617aee6141e70a79e32]) (by decide+kernel)
def stopd6_36:=stops 40 [0x3802468000419e6201000f34c670800693141384004c5b081c01256c0020cf510003a4f410003a4f56c2001a4c50361001319c200069a68006c4b610006c4f6,0x24b3804c3d67000833d44000f33c6708001e698ce100056d319c200074a685d20801ce2000a29ce2010013149820d716e2000529ec207003491800833479a01,0x8000459e6d800459ead800689e200494d1e200296e1ec003a6e1e80022ee1ec322b8b76c00644f51011e00e7008621067ace100052d259c2064c]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 111 759 [0xf99deb514df3cce86caca73ba8f9d65250d9bdcef339fcce7ef74e7c7b20f076a7354a41f3f9f175529473f9f276699e6b9ba8c17e623e60f99cca3695a25e65,0x278c2d291c1f3c181fcf1ba284dc6d395d1466e8e99b64ade7474c6d216e676a1b436e777ed4e5d2896d]) (by decide+kernel)
def stopd6_37:=stops 40 [0x801155c73800a52513d800529a3cc33401a3cd0000a53cd0066803cdb000a53d5b0024f3c5b066803d5b005c6931001d2b8f5001d268f140003a4f10011668f3,0xe42d7e46f2028a71273882028a738d8902db40a796e29e13a5bc214f2dc53c30cb70028a71273802a1987b000a511539c0052a359e600294d8cf30014a8927a,0x84472f91146c4be9c3625f20101ea6da0101ce6da3d8f595e8f63788215347d20101da751a1ad2ed1e46b4af44804]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 88 766 [0xc6e8c8f391d1d7d3072aa9e6812ab94b65eb4a79c9e72369376bf935ebc90b75c4bf6c23249d282239fce1d919c4af67989cfcf06839a7a38a7890ac07cebd91,0x2ad3986f769cc37cb46479]) (by decide+kernel)
def stopd6_38:=stops 7 [0x5ff1ec12fe956bf63d881930f33ac40c98ad9d73840ba9dc202a46f4ea]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 11 762 [0x146537e750c951ab1]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++(stopd6_7++stopd6_8))))++(((stopd6_9++stopd6_10)++(stopd6_11++(stopd6_12++stopd6_13)))++((stopd6_14++stopd6_15)++(stopd6_16++(stopd6_17++stopd6_18)))))++((((stopd6_19++stopd6_20)++(stopd6_21++(stopd6_22++stopd6_23)))++((stopd6_24++stopd6_25)++(stopd6_26++(stopd6_27++stopd6_28))))++(((stopd6_29++stopd6_30)++(stopd6_31++(stopd6_32++stopd6_33)))++((stopd6_34++stopd6_35)++(stopd6_36++(stopd6_37++stopd6_38))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 (LA stopl6_7 stopl6_8)))) (LA (LA (LA stopl6_9 stopl6_10) (LA stopl6_11 (LA stopl6_12 stopl6_13))) (LA (LA stopl6_14 stopl6_15) (LA stopl6_16 (LA stopl6_17 stopl6_18))))) (LA (LA (LA (LA stopl6_19 stopl6_20) (LA stopl6_21 (LA stopl6_22 stopl6_23))) (LA (LA stopl6_24 stopl6_25) (LA stopl6_26 (LA stopl6_27 stopl6_28)))) (LA (LA (LA stopl6_29 stopl6_30) (LA stopl6_31 (LA stopl6_32 stopl6_33))) (LA (LA stopl6_34 stopl6_35) (LA stopl6_36 (LA stopl6_37 stopl6_38))))))
def stop_x_6:=toC256 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1527=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 302 302 1527 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1527) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x819341850b50030a1ea0800c08968c285eb04c5d850b02ec00c607a8018c0fd00303584d000c15613400338064d000c38b3d400ce029341833a78dd0030674f5,0x81043bdb0218112d103021dc2010c08973018fec023f820898eb0414210eb043021e43460f297a0800c0892801812826a0140c089a808830224a002263c400c0,0x3400a0626a002f461ead00263c5a00181934900061fa17a30bd680060a4d1a0018293c683151dd3]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 366 305 [0xda99f29ad20e51660200e43a99f0b4050220fb0a8a430454d21c550d590f09334872dc42406ac81a4389fb2295435640d21ea1e126feece78aa43d44237fa9cf,0xb8b6a1b19ada45d5af288a0da96bda41d32e888fd81da0821b059f047285cffb2b483a24b6ed58d050a229d69b26dcfac68a83f5e5f7ec13b4a8a83c28541456,0xf34e4439a55efcad4b486f6a074a0c4f4e59e67dcc32b5a8c48cf884304167c41185da0e5154102f357029ef350981a0a66078cc3109a20f192b5a0c299f2d6f,0x41b52d7b519410a076c5a35a1af115152992a286ca144baf48dd8864961ebc0475d631578541b1b4a8d0db53dd446f41c36b4e69464c1a1b49b38]) (by decide+kernel)
def stopd7_1:=stops 40 [0x1320061fa0b90c3af9099977c861e3e4072187880e430f9e43051f53a417ed0e34af25b904fb41932be406c95f2131772061e374623e97b2000c3d5a00194135,0x1001861250030c504d402818613501106184940263078801818c268004b461ea0800c3096801828c2680060a309e04ca62ec26461e3751fc26461fa1320061ea,0x103121fd381183bdb0218612d0e30430ef6051fc64cc15e6e23f824c60eb0430f18434]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 321 356 [0x87a90ca0689b4843290e503c23246d282760390e6bdd85871191e032195a0689f100c4ca6a2b15d47b6de150798751319a896bca92d066328296c5a15ab69445,0x5049428846544da6f5e045d13b90e4933e531c6b4aa0a768963d7975e0f0e88c850b50b9688c8702b44109fc84305ad7944a097debc0442a8a0506d28db0e230,0xc4534e8aa6be19c7448a45af2ada0c2bbada239b4129a7447e56de7462cfb1140b4ed6b51916fda0c38993250edab4106f5e5dd0d9928552a7ddda63a5a63258,0x3cd359f620e1a5a8e3a0c3cef30682b65e1ada8c55a59c55e2b47b88130955a46721855a3e]) (by decide+kernel)
def stopd7_2:=stops 40 [0x1819e7a8cfc78f90033f1e20067e3e400c2d413500a06164d40164c7880185832680065e3d52262ec2852176006243d400c487e8c5490ef9c90bf1824a90fd,0xfa013523c4544616a39134af1c3121de2070c3bd81c7f4c15e558e4c558e4c5d8e0a12ac70509760060579ca3800c394700187a920098f100b131e20062c0c9a,0xa15428fb003150a4d42845243ec00c149135103051fc3025551fa3025521]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 263 399 [0x8da0f688ed0a2282d68140d14b9028a548515b4a6bc6d056291761798a1c62155904f244467d8769514198cad3b6de50c61fae2813cd379295a730a0e9831319,0x9ad4853e4a85e898089dbcf29da7b39e2a85686ca2f65b82a88b70b4364b0c490341b4e7d4550a8686ea4381a239e079430a40d10bc11b4a21b4ad165a154f92,0x2a9254671d54e41785b6f4671d061b1b4418f5327d9d744750983a882d31aa85a86cad026852e6a849da0ea1348cc8168da9f4b412608ada9ad47328]) (by decide+kernel)
def stopd7_3:=stops 40 [0x142293100305064d000c141935003370a4d000c8c7a801918526a006743d400c15d1351918bd191851fa0862a3bd5262ec28551760062a3d400c547eaa1498fb,0xecf518b8bd043171fa0061a3e4100186939002be5e82002be7e880030fd004125eb058a27d8247f0414228fb040060a4d4044182935002931e20060a4c988018,0x303744d400c787a8018f0326a00606bc9a82003372680066e13b4d006e4c788cdc18f400304]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 335 429 [0xd8214cb56de7fb3676a288c13d88dd0b79e855bca6ca81167a2f93265f5cd5a98616a674456885fe440415a9044a153e92d974a1f74a14362355dd87505154c9,0x71376f4661d20e8db2dd0a41d3b4a3baf60e8202bb06d441d28e8ac743b5ed26db78db91a09bb745bbb39f508ba2d752d8b4a1cf2876dda06dd9cf17b8cee577,0x1f28d7b7cbe4c6f85f1b45e2a88f507f17959ca8e099e9671785bdd85f044df02633b3d2289a7c318b9c891d22fa88060e8118d9018a3c18d901105e17756a96,0xaf69874da0524dd451142895a3a0699f28307783b5318cdd12cd7488964e82e6bea20750dd43b439e21342b41319da14d94c6140a1cf109a0998e9]) (by decide+kernel)
def stopd7_4:=stops 40 [0x3268006380c9a00181ba2680063c0c9a0018182fd340a30030326800606bc9a00187221934003031c7a680800c0c9aa81818f5001931e2006383d400c701935,0x98f10098224f1011131e20800c4c98804c42e78801ed4c78804c29678800d94c788200302853100303564d0100181934503031e83030449e800606d49a00a83,0xc225ab078c2d4100182969296f80187a8200303652500306ecf518c1a5a804d58f1009991e21760131e2080263c4026a078805]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 493 439 [0x81d7c2c60e060ebbd9d034075703a38283a181cec0e5e3ce839590ab920eb6075701683a99e8399867074f73d1da2350e26c1d2c71483a3859d00e0e072714da,0xc1a5e25859134e78307ac2cabb2bc4a6f83b9933803b19d3bd1d48e83b78075b1b073f00e66076b03b3933a2201d7c271d76edc77aba02210e81d2c2368403b1,0x681e9c2307a32079f03cd83775dd7877c86c1e5c0f26078f545af5e241e2c0890c88ccf83c1807870b5483bb81e0c0d03bf8d83bdb3e0eee0161656a9d789a73,0x41f7c0fb607d70807cf23072773d03e981f3c23072300f9e07cb2077b037b81f1dcf40f8607bf00f7607b70a07b31b07af2d520eee20241eac8467c1e8c0eee0,0xc1016080703bd801fac03dd81e9c0f1e07872e7aa80fce360fa607b7040181ffc404d45cf1007fb0bc483fb81fcdcfa3461641fbc0fd607e700f9e07e300f5e0,0x10c107ea88c680d8820ec2083708c6208330820bc081a63234e792f0dd407c354362082b0413810df104118207c1036081773c204c101e07ef1b07bf03c981eb,0x84319d810be40109636eb876cbbc9d075f05a084d0216c10ae0214c2634082042798290212dcc01c2c6dcbbcdd58d07dde604239829129976041d820cc4686c2,0xd88180419aa1b020bc02c14888208978441855112f0087f27620551be08210f6087701096b7a6ce9c1d46ef308730437807632410d608674bd1a75bbb61de2e,0x1034c6210376041daa1b499dd8106e]) (by decide+kernel)
def stopd7_5:=stops 40 [0xb79ea002b461ea0220568c4d40441979351390030f5009065a804812d410019a925011066a49467c00c3d401c98c3d4010496a080541892808950624a00a6cb5,0xf1040061a4c5002003131002be5a82002be7ace0400f504006244d4400187a880400626a1c20061ea0060439eb0000c356000187a90580186a820110626a0060,0x861ed4868cf8c3c6e82a830f21a0058461ea00606e9e8006643d000cc87a8018b8f5040062e4d41000ad189a801868]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 394 545 [0x509bb85da9af0e798c04c643a07fe7882d0432b243886d46ba07f21ce7830432b2f2494e79418ee6348ea87a890fe169cf76438847646d1e2929cf28ce237263,0xe746c40c0aba2b75bf510302ce8b1d3750bbb50d8b6ebcd8358f9818743864173cd794d794d72f3c450aba8a4937a4d92b2516bcd971c1ac7cc79ebf3e6394c7,0x7e4360a28279a32867e3a0c77e436454955dc651de90493a41c9412704d374360ea3bd24dd3864a09e788a1575053c9c32474951b41574423644a8414d263c9b,0xf88eda6bcade78316d11be673c183fb174acf539d1cb01494ed4b49faf740a0c01a97d4e786d7ba2b524b0437ca8a0d73a1b27e4bc0497fbe7f329e4e0928247,0x87505f511cf52029102bc87a880d0c3a1b03623e7865d05cf0449d34ea2be4e8960edc74d7b7fade78c54de74a1b68dbcf4b4d3ac1d6]) (by decide+kernel)
def stopd7_6:=stops 40 [0x6fa62ec106ca63ac6ed317614390bb3671ecd9c117620284bb1008284fb041b2142758508dd97690a78bd0430f1a465002187919047857cdd1878d1f27857cbd,0xfad840c3f4110495e08a6caf6131fc59464caf101b2578dda4496e90e3765b9c1bb2f72262ec4262ec4024c7d8638f618e08bb0c7185d86382187d824c296759,0x110297609854bb9c68bb9c08d1f6d861a3e5b021869396c3121]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 262 569 [0x23505e217d47e66a0be5de090b42648ca0c6fcc91b23c12744d42bbf2ec2751f897c25023520291276031e7178a3490c0d10bd0815e37c2624ec87218aa37ea2,0xe6a237798da208123a3fcbc13bd252c64eb914eec880d123a3f9653ccb502d2b6a2c745e86de6ec52a417ad745ce87b178b5d268f776a40d173a4c2f3173a4d0,0xa29875a94bc5e0eaa1fdbcea0bca0ea7340ca6134f9d52069ccd3b0ea1ce3a02f464152069044abc560af0504488304488a82244fbaec46392b2089d071de93a,0x5525e01685db6f23417]) (by decide+kernel)
def stopd7_7:=stops 40 [0x4af14194478a09e23c504f13e28240a7141205b8a08029c504016e283e8ab445f64f97d902dc017d96e08012e9ea0097451ea5f268bb405f25db0b8e2bc8147b,0xe3bd543ac38c17a3bc124595f20754af11e821dc89e3fa02192ec864f13ec3a3fa221927d86c7f219205bb601c0f5219005b97e8ee075b0c8e2bd00a09562050,0x40ea95e0aa1ca9d63987caf1de9234eb103bd1d]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 259 453 [0xe1344318744c41cc0d108295ae75539c4f4436199228e6120e1a71360f69c368cc91012060414f5119cf505d8829c463e7529c0d0dbb39e2158311785bc237c5,0x701154e1ee8e73d4137d45cf109132fb263474087a088c6bec88a2929c40848784fc3821749090b213e215a4aa71c7b0d73911356120e29a63c1052b1fd38918,0x380c8f0b7abc978030110304401236060686eaf11babbb16c9a8ae0d01848bb9c244c8e8114ec5d2558a5f6487a]) (by decide+kernel)
def stopd7_8:=stops 40 [0xf0eb092275881d60ef6211c578eb020e75880960ee102ae57821573c67a2042ae6782157207382002ae7382004be7a8025f147a9cb9a2ec70d497f9d691e38af,0xc0fd3832ec0fd301345da03012ed89c715e73268bb17b34558817b2bd894513e2025c51fc3988caf902f6578809708770cc854956d80583d42a45583ac40ab07,0x381031f870a17b81816ec3117627ac0bb447181fa718103d401c607a8038]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 232 582 [0x29103cb1a03108044f74a8f76434b417bf3334427ba6a7b8212bb11bf3115e73034443847891c3dc473550406a7376538242e7036ece7892be600c21d4065e68,0x1433e00e8271e5a99f23478e46d0146310582503fd85c7ed154798c478669c18902b84394e2a1c471a90a4a4bf57808339229238f56202203a3b1a6fd5883ed2,0x45cfa22d263c12b18535e]) (by decide+kernel)
def stopd7_9:=stops 40 [0x811c0886a20470225a70404bd0470210494e0d596a0801c0892803812826a0141c089a808870224a002623c401c0819343850b50070a1ea0801c08969c0940fd,0x7ae038c0fd38c311f2704f581f24367181fa41e7181fa38e15a08e0a99da20e043b81042a533c83c10433c1600873820988eb0427a10eb047021e434e0f297a8,0xc0702064d301c287a82c070225a7020ef9fa08e04c494e00988f104704f42252f8e303f4e3020d3d701c60]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 422 595 [0xe74d849dcf8b998ca173fecad36e896dfb563414288a1974d9b6e7d631050fd797dfbf60ada7b3d8907850a829bcb4b533e169beb20e51b42676c27238f4c265,0x63cb1e0b3e221341b6179e6a3ca3693f750b9f23c28aa1be7502d128221211928ee76946b55437cead22e9da49d1c7e61b2ae676b5a49d46e9b11501da207a91,0x6fcc178fdcc383a53f52215bbf3b56da8f6c329568bedaa1d2906481a221c908f14393539bfe240688bcc550489e43ad0728aa08179ab97981a7381a2218900b,0x9074be38f4c26f1d02b41ca2a84c0bcca173e5f756892bbed113c945509f339c8f1a825f63381e96942e3f6022fed5d4add51e6310a028c62478886723c5e08e,0x28517da1674d901dcf820a1faf3d9ec10ce9079768edd414d9274b533e169c6321b8395eba137ee]) (by decide+kernel)
def stopd7_10:=stops 40 [0x20e043b011c09290d7c08e04435f0238112d3838a5e823810a950d20f0470221a41e08e044b411c0841a9282c070224b80e041df4d700c39c089ae0241381125,0x85c8549c2b411c20d3d4160387a823988f9c188b1c188b504704f4f913dc45c9c1441a7ae03828f5382b11f2704f451f208e103d4100387a9c1440f5007051ea,0x2020909d8082090ca434a9c484bd7c082090a1af81041214b4714484bd7cc0484fd21b602427e9cc85e1c345ca03]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 301 660 [0xa7f23749a029ec2a86f9d44ce8891c4853b893e417ab429cc053595437cd9ba5ab48ba2598a7986ca3ab9d5a14ce22e94a3a6c414de41568805222e9b0b9fe62,0x32b03437041d200a7f4334e814f6170a733db169175054388a2404044710b91c4c7bb2389562388bc785418989a2cf8206888e24103b1e26889d8e279bd378f0,0x7506a206ec0a9306ea1340549840a97734054990545908118c2a3c84d101a0bc16341cf010a8b3b39e151601780bc398304551031541fc361cf04dfdd9cf10a8,0x861536560686e27c1c2a7c0a2895608e2691faf8f7603ebea2b478e245e3c2a6caa07a382208885e0bc1888730]) (by decide+kernel)
def stopd7_11:=stops 40 [0xe8810488449c244404b7041084ce744122c0f7604265b8488cbb03dc704894e2024421dc2020a99dc0980a999e0980a99dec120a99de0837c54ce71042210ee,0x6f9ee083f421ce1fa118acf70fd451087b87eb148439c3f42063d83f5816e12268b3401225985484894e0884cb7144265b88091087302091087907440824422,0x89081ce0022439c004487788085708081be7302081be79071e50df2dd102081be83a2041037d271010df2dd1300df3dc65d8]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 288 680 [0x4eefd148a66a2455126c84789d8b9a064d951e55533e4780955d410123c123d59a6fd5913c8d44236940d0dc4f8f307761b9b816cb8ff88a6fcc4a5e91834065,0x3d12c494072f32b6a1b01c7cc7d64af7995b50dbd938ca8cf9cc360698c28533e086ea6328e7c9af01c2e32d3834aa438812762b140686e0829015b0ca8ad176,0x44a128c7e6083951549d281e62e512d3dfafa31c481a1b89f0793242880d0dea15b0ca8a15a11ac90c0d1ec98f762091e441734f64cb32a3ca3f762091a448f2,0]) (by decide+kernel)
def stopd7_12:=stops 40 [0x80303dc0069d03dc4fc770027e5b89f8fe1ea10b1de10b0739de8820ca9de00216a093805010b24e002160c93000978e7085a81de10b063b9f044877a20890ef,0x449fb02001107ec0800449c00411d3dc01b4843dfb00881127ec002064dbb142dfb00287b8e0010efec0800443fb040c7f76285f8e6057f604c0cfecc081efd,0x3b02006bf61010ee041124ccf1c1081cfd87042093f60410820fd810420938e0010e7ec380]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 300 701 [0x8f8e52940585a3594f042c2d1aca0527ca520846b2285ca520a8ce54672843cc2c1cb9a0b07015fe040f2d919c846720581b996c7988794b646522f1d4a51d4a,0x282cacaf7e164e02c7c90fc424ed8859182c9c1646b61e5f126163e0b61e11e0b9858d82c4d0c4ac1170e70981b858b82c3d0c0b1b058b82c4c161e0b0b4f53,0x23cc2d6c167613c426edf30b3709b0b6305afad85ad9059984d85ab82d4c169e7b5f7f66dbeb216960b470168610b33059f87f65059d80b37085998425290b2f,0xc6c8368e6162e040505b782c5c1b405b581724e9416c6416265cc2d5c167ea821b0b670589905a984da2d82fcc2d7c161e120b67058782d3c26dfd9679be64a5,0x69c36088d23b90b6f05b3a181a225e923d1274a416365cc11086c4105b782]) (by decide+kernel)
def stopd7_13:=stops 40 [0xc7f30285f8415d2fc230484127001182449c40460770221b08c10f21b0890ef0432e10cf0432e10ef0432e11821e32e1121dec5a3b881c57f6404df60440d7,0x77c0823043d10208c10f041181041c1046041271ab605b820011820e080046093808811824e002300c9b30285b806050f70010574f7001030cf7040023043c23,0x60c8df040181bec0317e2ba3f8aeb02fc03a607a90db0646fa4ab02bc930207b9200c0f]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 200 732 [0x9d2496944edb145b0f16ffa19d25bd917d64979a6819d242d32e8da6dd1efb86d1dfaaf7e8dea05b1f6ddf7e89fa79a8f0b49c7852754ac1efbc99258f154e62,0xb4e652728dd8b51ba89d14f724c4dbe68a33d4933299db696a3d878911cd7e1b911b6dc3729e50f433bc967697de4969e6867692c3133aca792d2b9a170b4b65,0x50a41e2813dff438b220d34f9f2506b8224f5501a028dbd2074489d15b8fe685d05ed42ea0744ec105c0]) (by decide+kernel)
def stopd7_14:=stops 40 [0x29c00bb95e818136152c08f0a960578ebb02bd808797cc5e3fb020c8d704c081ae0183235c100606b806140f7011181ee018063dc00ae96e0057581ee0030cb7,0x649a4000877b40940ef0bd0857b40818ee242021dc4a4043b893408412624d000449893400112e24d048cee1779457be1772bc5dcf15e885dcaf177205380177,0x8a4043be4042073c80010e7680025049da005011270017a10e7680020]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 248 305 [0x7810bab10c2d808208088408add8ad0a1743cc485ea7312795735079940ba3093a785d383d05b49e05cfa43a531a41e69e2d78ee893d0085d184a8d062ca0322,0xdda1805e982f2d0c0c490bd705e98460862485e782f2c178e0bc30177e0711efcb19057885dd8470c12383511c40507db4ce068176e8682d8790ea085d9ad85d,0xac17f60baf05fb82fcc0177e0be705b0bef05f582f9c085e382f8c8a990fd7817be8fb6efbf0bdb05d593e16320af0bdb5b0f0b190a992d81a163217ae0bcf05,0x14796320217a60c4956036c302c17e60606039dc2f2c189218060bef05fb82ecc17fe0bc705f982f]) (by decide+kernel)
def stopd7_15:=stops 40 [0x40f7240048cf790106fceb1559010eb14d9010ef112021dd2024a33da07d843b925c215efa40433df480877c80878cf6820610ee3030857a23030877a29010cf,0x1843dc90088112724002064d89142dc900287b920818fe2450bf24105104d89000829360424657891902dc009196e0048cbf1234857b1889197e3848caf24246,0x6da42bc36c434bf0db0952fc90e084127240821049c90e001127240800449c00409d3dc00b]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 254 771 [0xb8af7109386054620a8c42b01c30b53e2ba836c7838f5b4ada8250dca28f1b412ab3b53eecd7c3135f0c4d7abc5d9af562ef1f40c88b610c0b3b0c57ebc191e5,0xf3b6d97d895b05d2a28795edb1194150ddb61e5f67938715d0b61e10c2a846d2289b1ff03aea352e08c14143d5428a315e8a918228c34ec315e0885a369a7410,0xf6434a3ea247a44efda1b4913a8d248e9074ed136923a8d2675ed679be6539a6746d4f688c426edf32d5a6deba2516b59e6edbf74af6bda35]) (by decide+kernel)
def stopd7_16:=stops 40 [0x8bf082921049c004149127101051dc21a1121de0825421de12a1121de1b608af0db1c57b1a86d97ec661b65f86d902dc36c016e1b600bf0db1440f70db0028f7,0x19347450b500e8a1eaf81041487a20410521e0820a20938d58a2dc100082927011020a49c0041419361450b70028a1ee002463dc004e87b841418fe1450bf091,0x20850ef0852f1de2020789dc21d043b810074112500e82504d40287411350111d0449403a08]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 270 792 [0x7c49d32ed5b6816aeb41b57b86af7e8dea05b1eefbf4a3c2d416aa5e3ec790b4ad100b8a3dd4781306d3b451e22849a5fe3ca096a094f63ec1f6851e02254545,0x78cf694da5316abb414dab6d3676dbe645d46f7ba969276da27444efb0f0b5f3b43cad13b53cd996db45f626f9936a2b3cd9cca4cd2e87e5b6cb61e2c45db6d1,0x9de64d922f5949db2a569b6503437159bf040d0189f2b44aae5a80cbcc6d034e78b70595cc451e636c5a5bd2e7473040d4472851020511fdfb19caae5a828c7b,0x2e5eaedd32764c7bffc]) (by decide+kernel)
def stopd7_17:=stops 40 [0x77020818fe701031fc10304e9fd082063f8206e87f040c17e77040d78ee081af1fc082063bc206bc7794645f82285fe8285f9411d2fc26ca17e5030cbf2978bf,0x43495a004002256d81000896820012e25c200043b840200112e100021de11717e200043f821c217e2563f895842fc20b795e27210af081ab1dc103323f81040c,0x852f24e01264b7161085780c810fe08b8af041171de0800]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 400 830 [0xa4f1eff97996d5b56d04e0ba2d87823577c8808b3acf8b894580f38a64a099ccfbdb6168b9ba54752527f912d492e42dd9b231448b02d9aa5054f92a4428565b,0xc8d3d112834b5b76fbf7f6ac066da41eaeb3e4fdfbb6ce89a26b6944beeddb72132b49bda2542fecb65f657935226953049eb355ed57536d5ed36c578c90f257,0xe6ada9136ed3fa3f6793c0641129bff244de52835c11537a4913794cdf2854ad782bc312bca9f11709d5bc264a1325c9b62237a25ec4a9787490926e511f32c,0xe5921fda50a9f13411a86e6fd17b4944103fb4aea56fcefcbce50e92ed4f9445bd3bfe7eef092ab36eab469d4adb9df977cc5325e765c893c2a66d437fccda9f,0x105463a953448d3d1728dcdb4b9e3b261d5ae97d947255cc2d1b4edab471992ae854af2cc8daaead20ea7d05a75448d5a41d10617225ab483a82d3aae45f7e52,0x228dcd28d48bd1525b034c1669db110ad1a7c9a]) (by decide+kernel)
def stopd7_18:=stops 40 [0xa1ee00a0619ee00a5e3dc1042873e80850f70850474f709b0850f7085030cf70852f1ce080042893842940f75010a1ef1021439c2140c7b00d010f709b0010f7,0x20013724c51916e08a16fa0a16e50474b709b285b940c32dde142dca5e2dc014647b820050f72940b75050b78850b72818b701a0b701a0a1ee00a08e9ee13600,0x40d7936040020649d4040c7b807010f7840021ee00206bc938]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 605 739 [0xf87e2488955f41bb6e609674444c82eabf6c375c5dd22e4373c5681b8e420371c1e5b0dd3730667c373cf45187611996e53c8c90b6730dcb19f056c12907489b,0xf241ca86e48492b67893986ef89ba42c82e1b8e52cc86f78457f9886f5845c379c1bae7a51da4248690dd306e5a6de6ef09cbe7243c93f322390de32e70dc86e,0x3ced48e62e5b0381c049d20e840ca0dff06fb8380dcc5c375c52521bfee60c37ec82927612920a42be06e7a5c989248391e61bc63986fb837cd52be5b4524ec1,0xec8cf5b4d41318186e0e2b26ba53d4bb28389c1c467364387c099ccfbdb61c3627e9e9df90e1b1b10e1705dd4f7607098383d9f7ae7ca787058da7ca40e0b4fd,0x3b29e2376259b61cc1338197e0ca3071b93f52d5c871180e0f22259277b0ecb752fd4a234b61cc10c3b35b21c560ba30841c660c4307178328c0796d08468412,0x12170e570729b99afb6f445c4d81c9eb7cc11aa4a44392c3cd9d67c5de872393c09f988661935521c4e0e1327b7d2facdb0390c838fd4ec899df590c43071d94,0x4d44873ba1390e770739839bc1cd673e61190cc70d4c87338398c1cde0e6b3e530ec85d1a7a984e4399c2a7644cf0ec8651838dc44b21cc60397c1cb61085cc4,0x34f21d360e9707398398cefcc4b308c873983a4c074790745a9d9133c4b218860e3b10ec8731839cd12cd4e61d0e0e8300b3873f839ec21996af96c432dc188e,0x383b0d09c8669a1d90e67075f80ebb20eb77303acc21d5e670eab0753832ec1896169a40ea301d3eafbd0e9b074b839dc1cce73661390e7742321c569764333c,0x1ddecfa0be35b105d3838bc26d3ff2d248b82b6840c0eeb2a821dce0ee314948076383a1c90bd40edf076db9d40601dae00ed30076183a0c20ecf0765b98876,0xa979b62a4a43c0c99d0eff3d8565a19270ef7077983bedcddcb691d0beb0bcf2d1485d199f8c3bbc5b0ef773a5a5ee7c53c38cc8ddb4730ef3]) (by decide+kernel)
def stopd7_19:=stops 40 [0x421ce2720021ce00206ac93000819926c080040c93020010326ca02063d82060893980380819360010304ea6d080040c9b00081ba26c002060bf4980040d7926,0x18de81ee004acb70025610f70025740f700a025649c10050112700a02171a4e0140568449d404a07b8f380087b9b680087bc00010c7800021ce0020b79ce002b,0x100021ce2010008938e0400e7001171eed80043d4400087b00095a824e08004a093870800873870800941272530012824e0021c21ee0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 404 961 [0xe8d5136d4db09cc696b5b96eda0b9aff7efda4ce39f368a6e6d2977253d87bcf86d2d29b9b4a092a287b173d99736ca67325023668bb9c4a57646a29b724f65b,0x92db1118edbecf61522b64fe9436525910c9deef2334e97c9eb4b3befd9f746e19c426d8155d67cdfbf76caf4a251c9c84a3127c4939795931a5c64edbb7ed2a,0xf53a26ce6279d4f20244da06502875de8a4a20614f61a779e9a88a9e49fdba8ec249cfddb1034e727d9524813f3b65035a5d85b63d6a09c17473136ca9e9b397,0x744d953b9f2a71f252b6818b261f3594a0799791916be1d22e62424f233874b1d293d25a7dd11b7995b6d7329f7520749fa892f3b650fba549eb188af799f328,0x289426f9a47793baf37d8cbba5750f4d2b9867d27e3ae9e5d93ddcfac688d12ba50e6501c4739de2ef5f251b6350a15159c8139d64f3b655b9db62deef35cd70,0x4b74a141ce294524e648777e73135ccfb075b485173ade51a513529ea20441cd]) (by decide+kernel)
def stopd7_20:=stops 40 [0x881ce202103d810d596e086ac21ce0058421ce0070421ee032043d80045c73820011724e080043491a004002246d81000892820012e24c20004398402001126,0x20254a5e8809e2f410410133c1041013bc20808ca9de19210404ef44082080a1f902103d8104206923400821048c104217126101081cc201042093080840e71c,0x44201044b91080877a21010fe440821e4341040813bc20408ca9de6e21025f864840813bd1020810287880b227c108093e]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 346 1034 [0xcf5a4dd66ede76a1be6cd1adc9798b9d449448e516928e9a7593a5dffb534106538f946cca6929cc85f647492d2ca4efce825a097a2c77deffd85e6e4a2b11f3,0x469f3b96c24f366d8f3c6273b978ee274bed43928f30b46dcde4ad4b7ad68e93f9322e5d57295a2beb468eaa9ce03e684d664a2beb79b476a21eaeee79b9f764,0xa293b451ec39ab0fd94ba40aac1a9ce2562134427ab01050e80d0aaea0b6120a674e68e2e63e74b77423a4462136b983a4503623133b50e696eee0752b42429a,0x762a829f0e1f853cdb3956e3c7fe3caffb672da499f33e28ff226a1b15820c4ada9ceace7f9ca013b55d41017623b8956265280d01a12912a64fb569b390eda7,0x1ee3c0b7a991182e69e30cf7198a3d432879d2168da8f75ec4fca61fe520a3]) (by decide+kernel)
def stopd7_21:=stops 40 [0xb0414e10f216087949f043ca10cf1650857a21650877a20410d216890020885a20412e21c884020887221008221e881043495a24008225688104b897221010ee,0x421d2bc405a843b98e47f041043cee0493657820878d216801043c85b60410f21a0821eb887080410f21c3811e33c4043c77020b90875820b908790b0414e10e,0x10e293e0820e299e0820e29de1071487cef1010304ee1013c1dc1262021dc08dccaf1010a10ee087365d88081aa770]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 321 630 [0x2fc9f10a708d1e3c07cd0a6d263c42edcc42373247f37a6fc42ec4788f988d47885b928f10b3251f03cbd3e8181edf883d4375504428cfa4a4615c60ab340f25,0xd450c8224df9ce3c4d143a893d082261abdf8218e370430c882263d5e2f90431d0ea09b81a032189147a0744b80861a1d44ec44313523c5cea245b0290d2bc04,0xf07a821340fb8086f90d018083808678e63eb24310cf086d810d727c4434c0db10cf73b7cc44315c39c7d410cb0810436b2478839c321898f421ba90860865b9,0xa9af5613f2625644920e478bc312087b9ff89245ed9a76c4186863c43cc21de11f503efc19b820e0fac88758438c021ce0710e373a881157bf070c18603]) (by decide+kernel)
def stopd7_22:=stops 40 [0x885be0412e21cf840208873e0410d256f90020895be0412e25cf84043b9f0804112e7c2021def84043f81040e733c1040e73bc10409f3bc204f90f9de38ac89f,0xe2ae708087f08b45f020928d21680104948582092ae21c2010494870e0528cf101251dc083d4219e083d421de08a9c9f0454e10cf49d0857be0410d216f90020,0xd84043b8402b4774e1010efb43788b457880868eb402021d6d84043bc15a2bc71a2ad00]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 372 1086 [0x6a078f3b50bc7efc77eadd90ea1b83c5a8555a85fdf853bf67e5a59178ff62dbbf1282573f288fba7da31f73947034f8275ff04fd9251186527172ddb5af09ab,0x8547f33ed227bf4a386bfeb9b68063ff792a560685f142353ea947ed243135eaf02a7c411d58069921ad0e1a42d5608bb1ed0e2e558a40500d33da1bf560f1e5,0x5d3e43870427c5539a3796ea3434a68c04112e23c780699238c90b40719eace3246d8fa9c8c95aac428069815609bf2b63dd90ea2420903f95243dfa37a876c7,0x37041d21183aa63a7acafa84568a6e5118cb49f506ef412929d86ae09982e4477dc827c10a1ab0616a7cdc44315836a7e5bbccf864bf2518aca1b941193948c2,0x7e9940befc8739d3e67988e98afdfb469f46f31de652b51074]) (by decide+kernel)
def stopd7_23:=stops 40 [0x1010ee1010e7cee101070cee1d31010ee1073a10ee1010c14ee9c2021dc22d15c12d15c2025a3b85f44043b84043475080868ee402021d4804043ba70804112e,0x24d070049da0009d3dda001633dc9000bd3dc934001936252001bed07003bc9340c7f1268a8eec86ee5f20046ea75a00868eb046ea57b60868eb101127cee3a1,0x908207b929040d7252081eed071039c9341c4127242001ee4a40035c948007bb41c00e7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 407 1035 [0x69ec483534115f19a7b120c1186bb3942227611123088981d210cb47885d842cd50459c21265652ae4116f08ada9b1a765227c40455cf79f65222d61167432a3,0xc38dc460c2315293ea0dde8222fe0410d0d54958252c72b2c8b34a35b25919faac117b1b822eea89f117329a6fd58222e560216e8622d60425c8a55c822c6a68,0x2afcf3d2c84c30447c08778439c08d18467c21be10d33b0466c213e0412c54c9a32694a05588cb8464c231e118b23422360dc107484109b088238aa93e88ad08,0xfc188e38dd2fa6e0e21e613e2386119f2143560d3e0ea73d30d5a37473d29f38b9fa837e2e237e11bb0088db846cc0e188278a8911af08d58469c2336117f2a7,0xbf11d317d5e0b11c3470fb493d99045bd4ea2107106f5103f693cc485647f3106714720c16fe1ab46f50473c9f534df88e5958f618ab11043ac9f11a31f503e,0x47edce8da7a372023f6047dc223ce047cc223be1319423de423c647257e211eb08bf4764479c23c6b62bf47a4476c2fc11df08edada11d75b1109f2743f111d3,0x3bec8a7a3122b49e0295f389e8ccd457506a2b131911b4f46a411ef5b0608ff81c4f0]) (by decide+kernel)
def stopd7_24:=stops 40 [0x462fdf345477b45440e7680151ced002a3bd55a2bed0a2bda086aa3be404a93e4a40df9b64855641b64853641bf20715e38ddcaf1796838ef2520719f2049c9f,0xc7f903165f8aac8007d8a6c8007e91e8fed021cbf9018bf68f0af68f031df2003a3d45101ef35e40a206b80143de6bc80028d70017a28f7680231ef2000a37da,0x1200063dda280c7b85e862de134007bb400f0e76801e0649c62]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 279 1147 [0xc72a948a4cd11884534fd4170b51b8a3864fca2c00db0ac1c3a820e2432194560bdf1c18f014b024d594117e8ac39c2606884dd3e8a208052cacb0c550036c43,0xb29db03eff1163644052c2fc63c12695797f8929a3bb01884d13c10485ea22d89f94c8da1685b1e65ca67ff10bdb12fa7c53f7ce85e75182828386532797518a,0x96759390cc651474ed6b6a0bebc2854512806d99092a384dc94122efbfea72a95cc418d93f29474bfffd3d5c2db68a0b0571008184163bbb11c040c8e9f271fb,0x2d85b7fbd3693253984a795a2fc9f9ada0885a024e64e73193b42]) (by decide+kernel)
def stopd7_25:=stops 40 [0x2be4101bf3cc5564103cc00c596f2000c59ef2000df9e62ab2001e629b2001ea224003de400a07b91e802dc8f40503dda000873dda0f3803dc2f6816e00624b7,0xbb14d105fc80fb27da18395ef855641b72027c9f683d657b41eb09f3be405495ec7a3fb1d8ff2040c9f683e257a29037e6da2155906da21120df901024fb4175,0x720952ec7722ac718595600c2451ea2ab202a4eb14d1bf2ec40df9762aa20]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 251 354 [0xfb0328248e4f0c0327f3e3e3b61a728fcc5f817fed79527e3e3b6848edcc42486288bf123f05fd848e17ee288f5e23c6123b024f446348e17e612375b497e9e5,0x68e8c4d4100c0b144f470d49d7a5fa1129eae24a6d78927ad88824961470626f20895c494c8424d29e0b316bddc124f024964de5269011ff05a0248e46180e11,0x9a7c491c9e18267643d796c435e9f123447112bb7ebcd7abc449c9f12574fc1e5dd8634ab8a182633513e8e034e2410ae2c45644f0c0f023131912bc42fc9f0,0x438238704ece7cb889e2496470683dd580e1860d8dc4c75681627c305c8]) (by decide+kernel)
def stopd7_26:=stops 40 [0xecbb1c7e455be05c8cbe413e5d82e478cb63f1ec32791568817232f90409760b91038c100e4718089c8e301c831e7139157c831760b90a3af90a207980e428f3,0xe59ee0112cb70990018f71cb1fc26472cbf0990c5f84c80747a84c8e2bc904c903dc904c803dc66411560b90b39d6d81723ac17248758805c8eb05ca5197c83,0x169215e13215257b208fe1323ae5784c80a07b801cb2dc2640]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 303 361 [0x8711c49dc24e64430290e90af21d0937923126b10e10e8499c9590e28498c24be48c496c439421c47291a14a7401e9b48a1c4711348713697623143843821487,0x34a7d3b049cc092fa1c0170c8ca90945817d564b894392594f828d2904a0c3d8624d6005c32b125b231de9c49fc81569dc40ebc421cd78c388e2849ec9588e22,0xdb56c3c1402d12948f519c512905c9d1ee31e89481304a5c252604a5c212930aa2049fc24f6a88049dc24de126912670931a1c86094584a0cac6a20421c4a3c9,0x1510ac12a71b8254648c2bbc9f101156c04a7c0bae13d1c49f6d023a7f2214f05d35b129f20172c25364f0f69117602e3837251c1127]) (by decide+kernel)
def stopd7_27:=stops 40 [0xdb007b90f982bc40cb183b8654c15e00b18a093805058c24e02f1839cb18a077de3057be4860ef4840c1ce0121839c0243077868a43075897a43075884860ee,0x1849c9022061271c00c1ce487003093920400c24e00c04e9ee0058cc1ee480443093920018c26c4800969ee380183bc906307f1212d2fc70a3077120db207b92,0x968a3de3182fc4b4517e205183b84352183bcc34c15e21a2465f8bc8e30778e2060e724388]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 236 699 [0x30bb75410bf230bb3095b9185d7908cb61f6612b305d58a695e1aee4f888878102e0847918b8255e76080f918b8955a986bd807424f89539181a09519190ca8c,0x1376c4b4c18eea736259e2d8639869c4d896584b1d6d063d844258656257e04aec90fd0f389312bf5b0c6b2a742576048fb6291c300c8b20320cb5e089393e24,0x389346204a5c959ce242918645b9d0191ee712df0969812db0388c4b3c094980b7302596473d410da30c837389b0321dcfce26c4b5c1ff604b4c258e0c7b21e7,0xd8a2c8971830ad6d537a5fa709861390861390b0fb610c2eec8c1120309f15e08a3712db73117]) (by decide+kernel)
def stopd7_28:=stops 40 [0x3077a00400c256d81003096880060ef0e30400ef0e13057843982fca347f0ad3057820c60ef0d78c1de1c609d1de0803a3092be0428c21e0220a3093808c60f7,0x73820062824e1c200c1ce1c200c5049c0043983dc014696e00a3681ee3ce00c1ee002b4c1ce080063093a80c60f78400c1ee0035e3093a812d2dd7182bc12e,0x4103073871822073805c60e7040171849c100346123400801848db020061251000c1ce20100309387182]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 328 778 [0xdd3f4c7dc5ff2799470456d1d4a74fdb12f7157c897991aa7ae26d940c8907b9c4bbc8eec06025dea9cfeeffb27225d6b68e9cd944bacc9c8973844b8d4e1b2a,0x6d8f9172d940c890baa0a3a43af6426a4f33af64a446097984c0c14eae57136d1ab897fad825f6a704bfc2baba7a8ee8f0e25e65625ee43bf04bed4d5ddf5f53,0x2f846c3ca38ada311323064fa9c4d81a098f98894653abf3b62636131731b226161313237754f5c4b1d2260e7b4ecfc75f130f0985813075ab2a939044a6dce2,0xe44c4c267604cdc0e23131702bdd29c906c1c8266646092db996c4cbd539c7704bbc2361279ed93cc884adc2656d7b0b209938e757e7cf6c4256e161a79c4d86,0x948e799d7898984d2c14eae57136d1ab89a3b5e2686b6ee0997a9c133f247a88c19cf5e4ab89a3849580931846b5eee26861e899f8af258391333230497c33b0,0x1188c7565393539d1a43377123898d982]) (by decide+kernel)
def stopd7_29:=stops 40 [0x829cc1d65ca3d820a73c610b2e53c5d8b2982bd90c324af4408d1842d12004610b442011843d10718233d1083077a20478c21a74678bd0440d1848d002206123,0x9f307784f90f983bd29c115e43a60af0443a60ef0e30416a77a52982bd9147f4a33057824a12bc11e34610b4008f1842db023c610d0e30478cf0417278c2160,0x9521c608ef0e30468eb401c608eb401c608ef400a51842c38c14a33df2004610b7c1c608cf7c801184adf08307782]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 228 1177 [0x821a0744b843135309a98508e23134f084d3d50036c86a431460a7c00db23470460cf7013f23851185e7af0f7468c020b009ef0d10ea552b39c04fcec484a2b,0xad85d7bbff6c022b45a0af525c3fc95754e9c4d5c26ae472eae0af3dc06d827c2713572b884495ea4339c04fd510ae0521880036c179e1a39cf72196d1d400db,0x4b8ae27c11cba097568e5dd88e507862b84316bc4728ac5d8aeaf5e20e8fdddc4d6c0105ad89]) (by decide+kernel)
def stopd7_30:=stops 40 [0x95e0992caf4033208eb1673460eb0474a60eb04c9257b63460eb4868c1d6812183ac1097983ae7083077883460eb4020c1d6d84183bc38c13239d69521c608eb,0xb2c7b964818fe08b2c5fbe5458ef44a8b1dea8b1039c02a2c73805458ef0024a58f57c20b1fc884163fa7082c7f082c40f61000b1ec200163f811d3983ac1326,0x400487f085457080090f710a8af101a25d8812f2ec409297e00b240c9b0008]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 270 1228 [0xf47086a9dd7a3974f88c4cfc8e0c07a86ff5d46ac0d15ba7e7518ac21ac75e9b95189af8980df80a1c0d181bd34f8388c163a532a3298ad1a7c0075d2ea5d5a3,0x4e62e26e6298009d88d3988e7fbf4f01bf0226e26ce2980df840ac06fc0884dbc26d604d9c2e8100df8e626c657bf29db08653db472e9f574750051c12e28e09,0x3875299ba055843a94d24f89bfb9c1d226ee137b2ba013b0826deb626f60f136f107c8b9a84244dcc2eae804ec209b1ad89b1884679aa6a7e93c15820e26ee23,0x13f04e1c272ea62c5600b384fdbea30c4e4c09c7a7e271613877347094d30cfa51f3cfe44e0c0c4dfc0270616ad1cc048da0494c453560]) (by decide+kernel)
def stopd7_31:=stops 40 [0x805490e700a921de1a29081e60034521e60034521f625e9081e6004bd21e6004bd21f625e1a25d80125487a80125487e892868977384243f8424207b080090f6,0x63bf216207b00c858f60190b1fc9043cbe64f1fc024a07b804818f7001165b8008b487b801352dd2062fc22c7f08b485f807490f5249081ee480243dd5242073,0x12acb74ab1fc0160c3429b0045d2c7b960c3427f0e2c40e71c00b1ce3801]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 344 1254 [0x1cc19f8a0a2031002060e73f294c01932d70040c081c4018b88cd6e50502d0040c156f39f98c6d01032577fa3f7cc18f3016705a76ab125bce7e8c2dbc12d2f3,0x2d7036325fffe56f34b5adcb5544171884030e6730673061b5b6ab1739fcfcd8242edbf6f39f969eda842b1739f8cfd05bfc12d01f345480e8d7ff3d74b55406,0x402461eeb8073e03632ffff171b799dab681b19edbb52a9afca33ff35c1118c02e7738d243eff7b8d7e2c054d4d0bfffc0d23bb1ac81cfbff1d82402ab00f34,0xc8d398285c0a869cc5ca469cd1d41041c465a885d1a7d021cdd80746e7c7c605568d275f91b6ff7b8d7e9e5e60ba5fffe9fcc06d8eec6925ffc0d8daf480556,0x21749fffa7aa7ffa1b42d11db2a339a1ffc46d17b7]) (by decide+kernel)
def stopd7_32:=stops 40 [0xf5428b1049c02a14592710d5458ef0955458ef2438b1049c90e0059270058274f7002c658f72400b064d8900bc7b922c18fe2428b104d89001459360044340f7,0x160c7f160dd0fe785831dcf0b063f828cb063b9e160c7780745a826a0143a2c9a807458326801d5e3d400a2c19360118b1ee00b743dc00abc7b8a2c18fe8c58b,0x3cbc73800d72c7b9b7802c7b807858e72cb8bf0872c5f960cc8fe045831fce0b063f8b0609d3fa1]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 196 1269 [0x56fc7e623997413ef0db13ef084fac7313b39889f592796c799a745c6da12f94c42789f3f49f539d4e61cc427cea9cca84f9c096c56ce627c645b62e090d3fff,0xed8a305d5c404ec00a791e74500c20d2b622713ff0b9ffdb02cb0909fd844045617b12bfe917008ac08ad8bb5f201158a7cc427eea9cc4fdc84027e648eaa031,0x2b35f90501dccb7ce36902ab2a9cc40456034e6029ee61e753e254c054c205]) (by decide+kernel)
def stopd7_33:=stops 40 [0xc9b002c18275368400b064d80160dd13600f0b0649803c2c19360a30058324ca0b063dc0382c7bc20058f700f0b0649c032896e0035cb7001af78f736f0178f7,0x8ba840963bd10ba963bc00e0963dc0165c7bb60058f50010e58f7003665b801b3a07b80653a07ba82d40f71e70058f700583324d81002c1936505831ec01c160,0x1090cf3cc42433cbb109d85d020028e7a801470cf3d400a38a3d400a3fe3c400a3fe3e400848a39e23d613e58ef2c7365d]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 271 1281 [0x18115b2893e9404561906404036cd216b3bd013b08a796c41404ec245b5d6807c6d9e41739d442bff140c118c13d0285005569fc66d4720ca7ed3216f99527f3,0x39a146842db1465571013b0029e4c1d2db104036daabf24c84eaff41695a96bda3ee48201915031013b2b62129f6ffe05013b082976a022b1513694455f2c81f,0xbb1095440c36089a1b06a73c473c10178082093f23457884f4f02d46069cc6d014f27764e9cc4081730013b54e62303a25b74a17fe8d70446300bedcf9c71f3,0x1d82]) (by decide+kernel)
def stopd7_34:=stops 40 [0xf176193f8bb440bf1b6103f8bb05f881e60807e3cc006fc7986fc5d8efc55a57fe2ed2b7f1760033ff1e619ff8bbd9f8ba15f881e60057e3cc257f17638424ab,0x8a0cf2fd6462fc92c144116240160a459f0211733c45c39cbf440845ccf0422e40e7040045ce70022f40f7011045ce7007525b820022e77b6fc5d87dfe2ec27f,0x1b0816e03616e01646148bac8c28df00b055045c00a0cf3dc02c8c7b]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 209 416 [0x1fa9957235050ec2f0870143b48e222682253a315894624211230602ec143b27a383234294e0884d21c48121c450e0a3120444d29c176538a1ea08210e205e20,0x6880d106c4846d0a239278a14475386c10787aca2fd384c102053f02ae5580a9f9db23529855ca31023a820282ae4510c85ce751073127881a21714f1e60a]) (by decide+kernel)
def stopd7_35:=stops 40 [0x1b09fd8cae4fa59ec27f632a93e963b09f1db08fd84464fec12727c96c206b9201b0d7103961dc5d238af1cb2519e3961e33c72c20738e00b0e7d9289fd8789f,0x97e19fd0bf3ab0cf2fc33cea4bf00e833cf5d840b601b0b637dd85f6c37b2f966c207b0059b0f61cb088ccf1cb049ccf243961041c90e00b107d8409701b0970,0x7565b803ab0cf3dc00679d49eeb1717e2002c3f81067]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 284 1298 [0x8350985a36b3feab045c39c26ec4840888620aec415d885616c312047ba409356368256813b07e282191a20344ace710236ec2823994a7043646820886867762,0x4c4d10ce53816856a06d0ed5ee18a5fc489abfdc3043c39c261cf513b29c41b15411862a87682473c12d40821515d88aa18220682aa08d442f1086219ea1347b,0x8200d7b98225cc79829fd68125a9d9e4d5bffc42d4f0fa709894585be69e0a05ca7]) (by decide+kernel)
def stopd7_36:=stops 40 [0xbe3fb2e8f6cb63d8b2ac2f8c3c816e216103d8018796e0162e3ddb00587a8800b0f60e100b0f70010eb0f700cb2b0f750b031ee0800679eea033cb70019fd0f7,0x579ca3803a394700747a881c28ee14402bce71c2881ce385103dc00a0af39c70014738e0028f724a881ee4802a3dd98c7b6611ee708587f084612f8125a95ec,0xe0c5f92704f927018df1db8ae10383c4ef1039d1de01d]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 227 1297 [0xa3fa9d9e6c5d5bffdd8900bb80d0ed39e8513c0a4385e7f14830a3d846a5b012309b1e70da1e70da11a70da1147f5386de8a3d93c2df3104420099846d279b2a,0x524c291e051e0844629264f7cf348c39bb0d881428c523c26d3e33cd06d187339a311cd188583111e1b8a438522c2b148311e0810620578204f560824f1b6d8,0x41e2c671dc4e93b3244afc63c9c142fedf3149f043429362f82d203427539c525c81473149728750e08]) (by decide+kernel)
def stopd7_37:=stops 40 [0x1cc3806e3d8700dc7392dc18f61c156578e0090ef103801de1563f8e0ab2fc7062b87062f89380c6f127818fe24182fcfe2414618fe241af1fc182bcaf1c18af,0x7000c7b120c1127b1200e0322c4803c0c9b1200182fd362414600326c48006bc9b000c15e738e0018e71c0031ee2c618b72401c1ae480380c8b9200f0f71c037,0x23c016e3800449ce5b200b7250001ae3804439c01bc96e484e401ee38006398]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 417 1320 [0x297d9e97ffff31025befd97d017c2636a3b52d8b66db62f750a14e012e4512fb3c9db1b4b6cabf297d1ec59f4f6cb6ca09d8aa17dba59824009708ad3b57ba62,0x1ab681342508f68ed1361b0423d83682044732d410d944d0d8e3282aa11d33a4881297d1474aac8bbf5e9521fae7ce24c93a0821fe39357bf22ebb08b99c6442,0x8db2db2a761b5505144526e4b3aceda089dad6af7cd73d0510d47497934e67295fbd679b1b49c7a85fdbe62145d8d64492d11b5ec2d3a49e1b5edad4279b43cd,0xcf317e84d96d8bf2a9464a45befda2779e81b44a0296a8b6adeb7edb68da288c696a8b50940aa5092fb3dd3869d36bda92659e6ed8da5b655f951bd27b7aa9cd,0x20d825ac9e13cc5fa1361b09b402d04836156a0a0d39cf0ab53b04421730b509b04239e5a]) (by decide+kernel)
def stopd7_38:=stops 40 [0x5b8e00156738e006f2738bc8e00728e0090e7103801ce487004893921038024e002acb71c002acf71791c00f5103801ee3800579ce3805639c894016e11e00a7,0x21e578e0b92ac705c97614e15e558e0a72ac705397638c54af2496e4f8e3132ac71889563921039c40e2073921c90824e4840e20938e2015e738e2158e722520,0x124bb27c718b95e387cc8f1c29257881c1aa778e4b92bc40e0b53bd2e47f1c]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 283 1387 [0xb9881d58e8121bc991e713679ca1372dd9ee412de694946e882539f3d9e97ffff346eed4228405116d2784f30b43750d85e673dd8906c4d11cf0420b692f30da,0x483a9dd5b694e7cf4a5d2bb108130645cca84d98fec2f24ede7cf0034c08dd5ee9e64bd0a4e7398e20d80486e6079c891d1283de70d942ab192ecb76dba900df,0x1578220290810b7985a27c123988aa9aa90d0834886240af422f08684217a0347a738839ab011aa39c454dd006fc012195ae742ba6ed052ec406881080c09a76,0x431115e2]) (by decide+kernel)
def stopd7_39:=stops 40 [0x95e38aa4af1c492558e37f2ac707495e38344ab1c25e55881c386778e9881c77881c5fe7797e881c77ce1038ef1791038ef1c4925d8e37f2ec5e4417e38984af,0xa3d7e0a1433e7e1138a3e417c207a8201f0f5f82881ea03e0a3d45cc50e91e3f0aacb50028748f1151f85a8e3192bc713295e38ebcaf1c4c6578e1bd2bc71d6,0x42e7f0f505f050cf91731432c45cc50cb505f089cf92271432e7e0a31b3d45cfe]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 237 1388 [0x2406e2bcee62f42b9e39828142f21c3a21893e6e73374f80b3817b9cea20167022be615ef27c570dcc06fc0048615eb0af393e2b7ee6544c1aa89ba7cbcc15e8,0x55154e7154a70dd41fc551237f762760afb902a8857dc6342bee04ec8684204ad21484413999a23df99bd44350059c9024090e02ce042f410c98ae991cc57ac,0x1a70d82c0615416032160b0b03902c0642bf642046315ff213440682f31aa8815fb3b102bf6]) (by decide+kernel)
def stopd7_40:=stops 40 [0x88a2df60a207b80d828f70097a5b8cd800c7b0cd862f8464d16608464d1e680464b34008464f30463a5b8a31d2dfe1a2e417c347ca0f85ca005f0f905f0c6cf5,0x2ba5245e30aa46f8a66727c533293fb051035c06c146b80d828df4b3d828df4b1d828dfd863e4f886ec27c43760a37f609993e12bb09f095d828df145565b8a,0x3c0d48fe0d7a91fc2a2e8b5d82881ec0360a3d956c2f80461549170]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 175 1411 [0x150b0441119c864682aa08822226299c14340bea4305d442686c4ec4246ea276227108a0111811028044604182b06902b8ad54e715440830560d203715aa9ce2,0x5d35b9f0223002762a046aa2346688d5e21b515a545682ec4431541046a14289]) (by decide+kernel)
def stopd7_41:=stops 40 [0x517612a68bb6691fc594517c20a61a5784a86897620254bf225345da02252ec115596e44a0801ee01e06a49b000d7a926c08544b71514bd2dc546216e2a218b7,0x40f3001a228f30024a28f53a11028fe102870cfe9c2051fc205103d8400147b080028fe102881ee2000a3dd526397e0131451eacd63d804c3147aa60aa2ed2fd,0x8b147bc6485f8458a2fc41521039c41402439c4140243bca746f0d114]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 232 1418 [0xfb7db8fb80f9e81878e3c189001a61462f67468115789f529c7c7a3121d3d9c126694f8737a8aa7388e7a86c369adcf81118013b14069c369d89d88cd0d8900a,0xe7a18f5602ce0052c08c780c18a16815321a5d4554a39fad4ea2dbd15528ca9f3f0aa928b31c473248aea1b48e6594ff7e4aa901d32310101f3d22dc160e0f48,0xd947216a7824fa718b6d949236a7822b6a27822e768504f173b4a2ede908517f60a2348f47511c3880e1ea23]) (by decide+kernel)
def stopd7_42:=stops 40 [0xbc61a32fc744517ea880d19ce0150d19ce0150d19de53aa8af14cda5b8758a207b000eb147b000eb147f00467147b882808829271050118f71058c5f808c90f7,0xa8ef5418bf18d1fc03a547aaa6732ed9c55176a850879fca8c84bf011150a49c01038a3dc02a8c7baa8c5f8074a8526a299bcb7011868cf71d1145b801d1147,0x40151ce015503dc02a08939c0445473805418f70031a5b802072dc02aac77820]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 267 1420 [0x80b23918bbb059bc2cd60590c8c4599c2c7e4348f46ec5513c1045c0d0598c9e217165f0b165b1cedae62caeb69e2cb61657000e98594c4e5f08f4fa7679b2db,0xd308a1e3e60ce74c59dc03a64fb62cee46b9d401d32354ea00e9ade0859cc2cc6ffc059bcaa0b39ad8278b35859cc93cb7ffa2f8b2fbff48599c0bff2d8889f,0xe277a2d1640bf346aa0b3d85a1c03a6f764480048c2312b5ef4a111f3108b418167f0076e9f95725848793bd1ff39a3443a820b5c4608aa0d4068059ec3cc480,0x8076e169713fe65549593ecca31068d07310ba270169323988d1822b168f1ed4bb079857cfb922d0]) (by decide+kernel)
def stopd7_43:=stops 40 [0x293100e85064d403a8c7a807518526a01d743d400a1d93d59dd515ef812a33d507397ea843cbe6751fc2e5517614ea8bb4409519ea885639c12a2073805558e7,0xb25bc6e85b807028d7161145f800f7147f0a5c5f801570fe702831bf0850637e3562fc1462fe30d797f186d4bf8c5de5f94fc62fe310397e0223a149a8074452,0x53e0231ee0231039ef1230a3de30a0c7b801b5147b8071d0d7002]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 234 1446 [0x6f21d7b87101e76f56f50eb9a0b7a76438233a327e0076e56ae33f01d308c4041006992304186a3c182120034c2201db85f344fc11a0c3956068839cfc5c0a23,0x35eb74c50785a2fed49ead811183c6d162788b05a12fa2967406bc7fe9f4e2542ed4b6f42fd384d05b4fff1465452f80e982f97ff0b4bcd1a02d0d7f301a4369,0x1577dffe16f32a322e99753d7eb229e8df334e8219fff7946015793d20034cece68ff89053fff328cda9fcfe7f5228c02af27a7bd680]) (by decide+kernel)
def stopd7_44:=stops 40 [0x28eccd73b10028d7502831ee01c0a0c8bc20028d7840050645c03c147b808d58f7040231eea2316f12316f18316e0230d79ee006d4b701186d4f70118bbcf7,0x3d400ab87b07080147b8067d147bc00028d720b0028d7009925b8067b2dc4e400a3dd9e400a3dc01358a3d401348a3d401918a3d401da96e00ab4b7004ce28f5,0xa2068f31442e1ec76a40b72ad205b80161147b800f7147b0014b8f70028d1e6d800a]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 272 1430 [0xb6393c16736305a7c4dccd934fecc9ed4bd113c5b7c2db642dae272412ac087677a121669c3691bb2bdb94210463e6bff5f8b6985b3dcc4f1362d9e42d9612f3,0x8b7b85a2c51ca16db09e6d3d1367316d75b16f3216ef216eb0b31806bc7fe9f4ecf362dceab6a5b27f1236ef427d382d462737266b927245b8c083ef5e45b4c0,0xe76d1baa0169300a035b29fc4090affc503046304fa803a613cf4e45a3c139cc5b8d6f980d00d073c42a70e70870e7890309fdd88068d8bd5916df29f829e20d,0x470f527eec87051822d3616ef0035eb7cc3ea0b75813c5a5c29e1b56c088c0387a88f9e83c16e702789b0]) (by decide+kernel)
def stopd7_45:=stops 40 [0xe0326a01d06e89a8074f0f500e9e064d403a0d793500e84ecf50400764f50018764f40018764f501b8764f40a915a8eb0455a57823b72bcc859fcbf0f71440f6,0xa82009967a8200e8d2622003a3d440200e9350e100e8f500e821cf58001d1ab0003a3d482c03a3540056ba3d410074452988200e8326aa1d063d403a707a8074,0x420a32fef04e97f0af17e14778af0a30d78ef0d70c5f861352fde06bc77807590f500e971ea0803a5c9]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 314 821 [0x44210adf0e85bec0bb116f21d43dbc9a245a7c84d055bf1f983a827e6473980ca8fcc066bea2a90e842380308747301913487034c608e2108adfce5edf4c13c1,0x80ce751084211c42e26bbe5201e70e8da3bb0189a23a4068842108e2170f5df288d04018b85aa15e8b8391edf8e217030b7fb9ca72027ee2890b7d8443a015cc,0x5c7d4d187de92b1afead9b6ec4067585c2c08e6238d38b8185c6cade8e5380d4e7a90e225e217307521c9780c11cc7149702e06c62e2e76032de19ce170709d,0x8afe4173b0b9b85ccc97b885c8c8398923171f2118b9785cac5bab645c9d6c7a29660d1b0db172347a3041a2e]) (by decide+kernel)
def stopd7_46:=stops 40 [0x81ab1de09e063bc6dc317e52618bf7813a5fc2785f85f84e97f082fcbf7817e57bc0c17e778468627c234317e99a189f2950c5f851820c779b2862ec28c274bf,0x4e031be1842cbf0c2e25db80c2e27d97ab80c7db809d27dc0609d37c23c315e11e18bf4cf0c578f4862fe1020c6fc2e84fc20dd0df701ba1be2b218bf7958af7,0x5323f862992fca5c7f2970c5fb8644fb80cc8df0]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 275 1487 [0x47e81729e43b63f6d2876f5a045605c2d1b220a768bf623db1703eff128e52a2e7da17e31e668ad878a1676d30078cadd380a78a25b4ca8c4d21c00cf14e31e5,0x4e3a83d8da69d2fa165f2a4f41e7148a2a3e7515457fb09ca029e8f1b4bcc0f486d4fa88bfc718044601e30ff1e988ca65111947ea8e96b47e150afc68e98f6b,0xdfe0b45f870ad8f7b4a01579095b168157aa1698905ec29676997d17c9c3d6339a6959ffc63c72d2cea17eb9a334414bc8dba661d4600f184dfa624a2e6d30e9,0x548700d30019e2d84389d830c46add35258f4654f54ccd3465b109a438300cf0cf4e9e90]) (by decide+kernel)
def stopd7_47:=stops 40 [0x1f6801063edb020c7e86b85f020d70fe1018be100831fc20317f307f0530bf0d30bf0e51fc394117e1ca18bf3271fc319397e64a3f992862fc3b4317c2fe18be,0x4d11fc3dc317c1d618be1b91fc30dc97e49a3f926862ff2062fccb47f0c65a5f9258fe49618bf1f50c5f098862f8cac7f32b0c5f9948fe18ca4bf0c68bb0418d,0x1103e4af]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 299 853 [0x12de928bd785e4c2ee617432fd17ef79767d44a52203af3f4dbb208500c5684e97f6ec8bdd85edc5459936e480d02aa2b990ca106232a9c43c1a988cd3ab81a2,0x4c32bf17d30be7a74917cb479387897b8a3af45e0d2bf1a6bfa4668d9136309798a769474175b138bc9805e6df45d0d4e90940ebd1933e48be397e2f8617bf14,0x2f9e16202f7e17b7737adf318bedb19928beb85f2c2f9dc121e0b06a5a1207dc12ce22fae8f15f897b852ac4e0330c839d2417b30bcb85a17770ba3a98bf277a,0x5dec23945dec5bb62827a608220be23408cbe91829190e914e84d119a27621544213487066512af2fce5122fb62b38be997b88c5f0c2f76e78bcda9284c6a4a2,0xa7436c29ed8784f53182cb76c5ea2058bbf856c5d04f4c]) (by decide+kernel)
def stopd7_48:=stops 40 [0xe869ae2fdb000d33f44000d33f8109f97e1fe3f8438d997e10e5e65f97884397e10e22a5fa6b8fe3c637c40dd2be209895e47e3f8668fe9aa3fc40ed2bd34c7f,0x904003a4fd48b8bf0090d1f6800243edb00487e8208b2fc6447f5d70bf6c02e1fa0125c3f810c897e22617e1063fce1000fd10b8bf1000d1f6804003edb08007,0x40b8bb400971f6d801a3e5b0200693]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 326 1527 [0x299c28b8940acc03cd5e5356235c402fb27e985b4fdc4052c529938fc02d01535328fd02345f0990d008ae0688e9d88f0c514d588d7100b9d0e9bb15be620a7,0x10308db4c4db02fd372bf45cb41043feb8bd5d37316a7d6da27c0bcc14e201030d3933688560202062d39336a79d925fa767933ff0f01770da0206123a128da,0x1e3080f1a9897a5b65f44d7e83cb56836808190b9699da2c9c57e0780f181969595064d495f818fa9691014b0d30b61a1a88d7100c7c01a3a9794fbd26ad063,0x805a14d4f5a012e01a3823cfc05e012e4df0c6501031daf688e4779d38804469f85a90fe7311781c1a7ece3694c1001030bbd4020639a3a4ff656a3935104e2c,0x428d34d488021b004b91674b4e93c42103f]) (by decide+kernel)
def stopd7_49:=stops 40 [0xb713b0c5bb8dc18f7dc18274f785b831efb83743dc00b489d9ea29e3fa6d8fe4aa3fa6c8fe542b8bf5d30bf0a51fc295717eb8944bf0414a5fae345d825c68fb,0xe49c006b863dc0061353dc03c0d792700d0e5bb60403726a2006e3d840201b9361e1005b8f082007b8013b646b82002766b806852dda0c016e7720801ae01a04,0xa035e3dc038bc7b80bc13a7bc20178f701d2f1ee14602f1ce1460035]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 318 1542 [0x24b20121c0803a62ffe156b940dbc29134cc97757e179b3e9c09ec59d0b69997a50bfaf26bf027b05a3694c125d6d9b69ea5352085e07131cd1cb3a529d27aba,0x88c61cc01c6c89c2d2b43c77b38868c8393963281ab811b128efc690099914d85a81c8c066e2aa9cf105b14138b05d880d15a7622febc985a7ff4e4afca69d00,0xee022b2be65b761b10314b72256a781be69684e69cd4c65109e517e8186c2a78bf319419624186cb2c4bb1200d6d51217a89f51da4603a60da1a70da42bff101,0xda25b571013b0a7956d41cc41404ec91a5b4524329e3539a11fb2d811581e0dcc5ca5b28634cab20efe7b6ca8aca39fa78295641dec15239ff348e6ff58d7e0e,0x25a907870da2]) (by decide+kernel)
def stopd7_50:=stops 40 [0x2fcf70017e13a7bc20017e7b807817e738078182fd2708d0018d708d0018f74cd0018d72950018f70a30400324e146a031ee00d9431e614600274f78414600f7,0x87b802932dc0173bc3d403c0d59270401e0649d43c0c7bbc0c11273801b70c7b802930c7bbc2818f7005cef0326a01c3c3dc03c09d3de100787b8079d0f75018,0x280dd0f70dd0224f78403a1af08006e88b80701ba22e0056431ef183743dc03cac738200f0e70036e5b807836e7ba2a807]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 402 1566 [0x6504cd0d8900ab6bfc8a079727adbcc01e308db2d380a78a0f2616de65462f553e31afa4120f1e5b48d01e2c53a01700cf2e736bda0078c17d8971f9c036c8da,0xa857e14036c4d5251d9b5351202e6dc8b6d5b6cb3a507a302e2dad54977408ac5570a16679041e7c152d4ff685f5f6cace4dfe637a6a4a532483cdbda78bf27e,0x8c8533907ab5b5cc4a2673af398979abbdcf855529e6ea73b7934e39be62339942e7c4465aa244de1729e6ce7f9d20ecd520f4e1b54dad3488093a6b9ab46ee4,0xd011193b11429be6020f8607d8527283df8053cb6b5a515f31d4e59f8d35907bb57dad09c471c83db840b96cbec1ecda8488896cfd3ea22ff7b8c1ebca7fcc07,0x483e589c4a8c57cea207c7059fa791d2904e0ba39db2dba8029e15d41f7cc1cfc8140e6e46900d789fc4aab94f1b5734f44fe756489bb788c408cf5118c1ccdc,0xda01330a82907d30dab688b924957257ce86fd95acdd3b509ef1d36524a503e7a7e9e48ca294d2a0]) (by decide+kernel)
def stopd7_51:=stops 40 [0x1933004aee0326a18224274f700e0274d700e0304ea2e11e0031ce11e0031ee99e0031ce3d200b7840801af09412e3d20031ef081000c8bc25018d78418224f7,0x1c1ae0042cb700e05c4f3005eae0f3004aee0f500e033245c10070191750e031aea1c063ddc060893dc00610b3ddc0d7863dc0061713cc0380c2e299802f570,0x3272dc0063273dc019296e00c9431ee003b431ec005fc31ec00a64b70018a64f70052e5b802970c7b8070c8d704]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 421 907 [0x1dde0da00f3f3db66f98c4191989ca368652cdf0f3b0ca384f18db0c3f8650c30b6368c628460f37233f918d70c65861ec30e6e7a58c0f331b19330c9f864ec5,0xf0c45b98c1fb9e8656c0a9792142707a3b2d97a32ae118cf0c45b9afd19b46686c480508987b985b426de8ca9a9c6f8098583bcc279e194f09b140b0983848ac,0x19830cbfb4b94279b41e963632ee197b7b74656c3bc54bc32ee87a86c659c32ae192f0cb98b8251b119630a8d8649d7048cb78065ac1e8e183f219670cb18195,0x32ee199715a5199307a7993948d5f32d899c4660c2ad6652567f23086ada511a32b2538328a9d624663c338cbf9969a727e9e8662c9ee91273d27cfd0cc3ab69,0x636335611a19a73d6f87ad8668cc8c8c6f918ccf89fa7a05bec0cc78662c0cc3850ac1eaea764a45ba934095304d2d281a70da199b0cc995c055cc1ea664e4c6,0x7046425211334375051a19b71584ebb25bc1a8df461dee19b336d29e8d626a3713539a32d89180cd793e1db99a742468a70424f39e848c19af0b9e093c136333,0x2a03e7a36ce289c64408aeb49936a719486ab49936821ea63401faccd3ab820d4c60880d29d00beb32c7c80beb32eca]) (by decide+kernel)
def stopd7_52:=stops 40 [0x26c200063dc04c2dc100987b800d30f70e5005b87282007b872800c7ba80d58f704a031eea031719eea02b431eea06bc31ee1822591cf00312f00316e77618b7,0x431ec004c431ec00cacb70065618f7006525b800c6527b865c5b820cb8f70018d1e6080063499a004003266d81000c9a800d70f6040035c4d84000c7b0804003,0x49a18f71c10c5b80c818f70065a5b800c65a7b8024b2dc0125863dcef4316e007d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 487 1594 [0xb02338ea833c610ce3818cef8676d31c84018675c33a619cf0ce58a0b9af0671c0818ce1836e50cdfa63907ff0ccb865ec32761937561233762822a8ae242e7a,0x3c06be97a4da1a1b0d0b867ec3426b634e4bf2341e1a0b1b433d61a074c126c40f8d01867fc33f619f75b1a7261919f30cf78da19eb0cf385df4e1b550da199,0x86297740c7c065e44e345ec67feec12701e30d038103dd7c634560078cbe3a0226132ec81af81d9c0bd5f80f18689c34463606be1a1f4b52f71880f18201dcc1,0xc08cf587e3ab0caf132c4cbb33f4819781dac7da0ca180657c261d275f8d2187bae018f80cbdff8d1f97e34761a370197868cd2cc84e8078c32d484058667c32,0x8696c0cc634ae101c9be3a3346194727afc644c52eef3407be039327a34a65f8d278692c6c0e4c348e4fe64e0d178c6bbccfb220726076f0cd98653cbfffc643,0x4b73d3f1c4346e1a237317adf1a6b0d33b9e4b1234be1a47236231a330d0fb980f18683c213c0f09ea630088c34c601e333bd1a5f27f317e6d7893be49c682c2,0x38d39869bc077e1a6b4ab234c61a53040f93f9888d0206c5383401f98033cae34e600cf0d33a569671a4f040b9088c68ec344ee73fe7bfc086c34dea92bcbd1a,0xb5505024028cd0da055440a41b1040d11b1107c753295e2655997a67e9a70823083b9866dc334e194b2794bbbcc117c077e0fdb408be03bf0d3f869ec731a771,0x8270908826332a482233565cd1b435063623053b0dbb11a119b1a832760a354e6d0cf18455fe06d09a1]) (by decide+kernel)
def stopd7_53:=stops 40 [0x2a1eb0005431c1002673d41000f939c0440f939c01df96e01344b70400eccd768b005b9d882006b806892dc007b863d80075863d800dc96e0030dc9ee00934b7,0x34016e5c200b70111264f704009acf5009aa5b82004d27ab60403524a20100d493803c32dc1000ed39c0440ed39c01e096e0134cb76c080544944020151276c0,0x15a49e79a39800ad3cc01c18569ea002b4e04f70cd005b866800ad3de22e2dc3340443dc0440d73dda]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 338 1668 [0x74eae084e44f6cc6538214e088e780dd8841b106083620dd86c1a2a384f5318a78bebed946a089f11d044d6db14f27e715d11e999082b4574172ddb28a09d3c1,0x1a0345cf41cd9a39e1cdd86c4069ce9c54e8e098c21dd94e08225e268b9e8398d45b9f9c48e7823bb9f4680ea21a8f23b3a90eec06030e0d4585c0cac08350e6,0x4bcd313cd7e05ce089f5b42353e1a9b0d4b83605ce1a9373034d7a089b07d5f376231f3e6247050f447318a7f11e9b74cca4bf4f0897541e6ec42106ec104cd0,0x3886aac8c671a9b0453839a54eec409cf47cc6a5c879e200aec87a355639e230df31a930b3bd0fe68c02e709b0b637f289c6a9cbf07bae631aa302261ca7b7f3,0x1a2]) (by decide+kernel)
def stopd7_54:=stops 40 [0x8fc0007a862802dc3160003dc82c026f9ae0137cb700d225b80881ba73808990f701104c4e7100221ee008fcb7009ba5b8e0c42dc0444dd3dc034796e15ab8b7,0xee0142369eea1716e0141c09ee19a0141eea021cb71e300538f1802de0002f734ce1600034c47e0003560004c935c31600035e0006463c0005ee799c2c000798,0x129800873dc00439519ee01407b9ee0140759ee0145c3dc400507b804d72dd40b096e0142379]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 372 554 [0x664f0fcb0cdf9d86c4ec362070244d10ae1b0b7ccdbb12386dd96cc7cd0f50d5791c4f0fc76bcb6d008730da534e7af1360b99b0d88e90be488c6a7c8a1f9ff3,0x9db2fe9c14fe48d5b90ce391ba88a7760d619238307f24772411cf4cdd8358639efe4d4421ab3230fd30ce18d84e357e118c6aec2a89e1f9e17e356e1030d835,0x73c69646b5c086d37c440d06b6cee48d6b9088d4790d69853c6b1c330fdf033be6f95402d2614c6c8a06086f8278ad586b3c0d5b8418df1acb0358e42787ed81,0x3c48c3fac9e80f9b433d61ae30cf993d0cf3ad88718cf5809cc61fce19ef2786d0d6f84099186a9dcc36849d821b1323091fb9a317e84dd38d6d91c18ee4bb92,0xb9c1b434364f433ee7024438c67ec02342e4f1a0f27a19e75b10e319eb13a3187f98682c9f51186d3b101fde119fb6bc4d8d0193d0cfb9c0910e319fb008cff9,0x731c091aef0d7586]) (by decide+kernel)
def stopd7_55:=stops 40 [0xa07b802eda07b80475a07b80693a07b870802a33dc0043d63dc1000873dc00438d99ee0021cbccf72f10010e7b801152dc004388a9ee0045681ee1c20021cf7,0x44000d33d8109f96e08009f9ee08012c9e60800ed9ea003de81ee003ae81ee02e503dc400a07ba3b870803d438401c39ee1fe00b70ff0e1007b80387a07b87f8,0x1000833dc4005c7b880015a7b880068f3100801a4cd0080079a01008026738402009ab61000f56c201004d40069ae3ddb000d33d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 395 1724 [0x4558fad42035e0e6205d1439db426c6b406bc7ffef9f1cd9ccb7ec2de7ce26dad29cc4bcc6d6b4b522f901d3208b32111873173f691ae656a006bcb1cd9cedfb,0x16a0c746c4d0092dcc6d17a2fced805f6136100c8258249d7e0f75cc65158834c01364cf3b2a40bec116eb6843605f62f31c6b2d06d9563b266da1b72d475bcc,0x45e7ff6369db5018140a3d4f02b30c5d022373102b33174088dcd9c288940acc04f6176179a383a88186c13b5635b5080d7843ffb5a38d3da0db2b563b2641b7,0x96b4c7668050ca0d907a6ca203ee98ee32bd05ce9e50a02868266cb9e7684c474c290143330f7cd3dc396ced3b3cd8b9ff87829e00bbb99dab683da008181e61,0xb6c4078c0d09b403eee67394a2edfe508c71da2b13ed1996e83008c3039b7998e5405e6a0e850040c568ac4f0048d684ca7520673c8b7980c463617df3b3a5f2,0xb57f6c48ed5b40d1d5686ed39b6546ed399aeafc44]) (by decide+kernel)
def stopd7_56:=stops 40 [0x2b6e1eed805c3d5b020171350092e1ec0800c89ee0802709ea2000d09ee2004c3dc004196e2000419ef384003d42ec4020093881c08024e200323dc40200c927,0xb60068f540d801e281b020098b6003ee7a82001d27a8048b8f70090d1e6800243cdb00487a82001167b82001a279820024a7a801912dc100b8c92700bae1ee00,0x2000b8f3400802e4cd0000ad3cc1004e33d4007496ad802e3d5b0200b9356c002b4f56c00d1e2d81003498]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 518 1753 [0x326c07dc375ec637561ba70dd186e7d501a992dc495a37363b5f29063f4013064d8d36b4da3311d31246e5c37260d8dc7846e0c36f646c090c5e61be6230d823,0xfc08dc3883a216c44ea4ba0f75d18c6eec28a4bff305cd8936acda1339d39afc0347045fa0b95a264babf03470dd5900fbac5986ef30059b0ddb86ecd06480ad,0xf7384ea05998c1bc32067314cc4050d6f06f2c0f6f31bc700f1ad938afc078cce0de186c29a881881fc361be6802432385658c95fc9740cbc375eb0e421a446e,0x180d8c37be1bcb3e720845d837b648e0c39bb06f5c73c1044627ea799b01e3607504f6c113603c6b0660ba2ef46f4d6c6f1c8dafd33bd0fe68c5f89b0f13c1bc,0xd6118de787a569db51982fcf9e9a4f3a7679b05c02234fd037cebfc06f5c03e601c18b788306f8c8400818398b80c7e460837be06f6c008180143734f1be70df,0xc153604901d40f9c400c5897a383048f3f06fdc2118646034b79f3ea2a88978b9e20f9e81beb08040c812018b206a73d1f35b41470062c0c537c6fcd8c6fbc37,0x608a310b9e300db02015d8e7cf1bf341335fcbf75be6f5e1cc01cd74700daf6789e37eee7b7c508d780dff8e7a0da3e637f6041a803b6050a7a437dee6118ee7,0x20c1135f4be744021b1cf9ea63a3816a713d73d088aeec409cf47cc701c879f50d891c978311045513]) (by decide+kernel)
def stopd7_57:=stops 40 [0xc4e70400374e700542b8f700ba61ee00294b70014ab8f700b8944f70400294f7040093cf30419a00f700b8d1e60802e3499800ad3479820055e69310400abcf5,0x76c81ea09a54b7100886a49cf0c816e083b481ce78240b704403e4e73bf205b8a78ee0053cb7009b65b802552dc0642553dc026c96e00514a70400514e704004,0x242068f3409081e60834481e69085c3d82ec4022093882068f3402081e62034c81ec0896481e608]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 344 565 [0x7a2df48d4f97e381e1c072fb237f60df3a710730d398a7312a9471a3b0e098a7a74f471bf72ba53fe740688e37f28c4381e283cea225fcc0673d1ea225f50d83,0x7f3b12adc8471868fcbf0706dcf9f4e6d0d3d998945655b91a3f0e0b841ec2e2382e01bc76bcdafc1c130e0595b91c031cd9895ce237a61b873b06ffc91c1873,0x6e3c086e5c2421186d33e71a7f0d3bb5e6c5c70bc3b1221065fadf2b5c8e17868fc16c6e2c6d0d71856e45c6c08e148e159d890709cf75c708c631c1f0269610,0x3040417643ab67504710c387e1c3b0e1b811b235b19f7028274f044d0d82089e98421c35060daa9cd1a466d3b04139e238664653881140f2372641b0434e73c0,0x1f39f80880c12b01460ea23d41c472b1c4b2b41ce927884b8158346388a78ac424c0216f1c472b0518301460c11028742b047]) (by decide+kernel)
def stopd7_58:=stops 40 [0x4b8409769d232a57a7384097c9ca1025f0409e297c2ca1025f0b284097e08204f1ba2ea65e57a2042ea678b293697c40514a70440514e70426240e7041ba40e7,0xc90ed2bd1020ed33da7c7f442015443c3243e4af44083e4cf69d1fc3dc204be0eb0812f8204d17610370be101025f080812fda6c7f6991fc5d6b15e2ea9d657b,0x442011a46d120106da24020123609a849f4408964db4420d1f6890083ed10805a90f0]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 189 1810 [0xd18029611dd32530874681115eec0b51843a2a300db2799f0036c09e246006d811813a3baa4a7eeaf4f6fa0344600bf93f982bd15188e714fe5a880d15a47ce2,0x405e6162780246b9a6a730344804594e8ce606829f73c820c7169f744d4e67316bc3df9891a047dc495ecd5387ba014b3321d3cc6006d813c403874600296a94,0x8c3998e5]) (by decide+kernel)
def stopd7_59:=stops 40 [0x478f1ccf049da78cf0b9c85d880b92ecac42e4bb0a7c85d880a72ec29cac4bb6a31fc7c6b15e087c4f19e1723e25d8538f89768902436d1020d136d1081c090f,0x568fed5637b548ff9043cbe6a71fc10879a3ec6b47f0435a5fa3c88795e083a4f1ba8041e36c106e9e33db023da90d041da78cf6a51fdb02a8790d04783e4cf0,0xd663f881ad2fd15c7f1043a5f880b5347db588fe9ded5e5fb]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 248 1813 [0x73a8af875521c50d988408f9c410c5515e8c744ff1a0643b924dd02001672a88481c421dcb35110d10ea2a8a1d44cf0012303108680e0c8060682ca7061cc2f3,0x7f9a05582bea53a7512218902ac2194ea217349185a53101835c92531b41ce6539891cc4554d0afe6df48c7086171c8802f302c104c87ce2017c35cc4a1d0a1d,0x4034d52987319f9570c94ce60e210ee290427f985a2]) (by decide+kernel)
def stopd7_60:=stops 40 [0x7695ef8107699ed7a3fb5d8fe1522fe5582a837a75826b92bc405495e80107c9d6d8107c9de8e208af041f328cf1c70f92bdf020f933dadc7f6b51fc8746b4bf,0xcfb0931068fb0442a68fb1042a5f080442a7f2049a8eb04d8257a011a8eb6bf1fdf0805a90f4f11fd3c427cbf40083b4eb10083b4ee48f0457820ed94678e38,0x9e643e578e988f07da011e0fb6c71fc40c097c152d8a53854b6195a126207]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 223 1697 [0xd3023ce84238b9d0223881a2b0048d00c8ac102b026f11f5158300c89f1978656690137a180a5959411ccec42b007047e74afb62069ce95db148470440227b9a,0x75337402961f88a638ce54c06de2ec876f9fe183a03440c31c6343a382b60eaf9d08471001a60718d0ea21401a61c63734f800699080034c0e1af39822ece700,0x42e0e3589fdb37101674cd2002ce0060c0143814202969fc6a5337427ba7e689399b80e3393e1cc1c6]) (by decide+kernel)
def stopd7_61:=stops 40 [0x7df1ab87dbe1068fb7c8041f68010739b60839ee1be2010739be1cf70bf101ce5f87b84f97c1d613e5f04f9a2ec27ee17c2027cbe1013e5f8f5d62bc7ad3d4af,0x28076cb9043b6d9e7a826cd1db3d5008946d820dd9467a0041ea6d820f5b86f88041ea6f87adc2fc407a97ed963f87d9a2ecc1eb15ef902436df20106d826c92,0x13840699fc3623f081b12f8f24d16680f24b304da25bb62592ec76cd17]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 302 1819 [0x1276d4fcb8e4d7f6dc80f1875e6356c1fac6bfb7241429f881cb66bc2de2287471001e316f109164052c2b78bfa94e7e122cdbb22e34f5e0af114fcb6478da51,0x48811e188221c3897dd90c42de0070607568c75502d002f30aed49100d30056656902c9833fa833fb5e5d888633fb624044010d91eda99f85a85e28078d6dcdb,0x8e8ba8e2c18a307506a2061b050cf55103d9f30c00bcc1682329c410d44010d91ed0916168095900f1ad19b63f56c7e55fda32f4078c043e1c62c7f8c117f69,0x730de6ba51b45a03414919d68cd752497a3f55a37a89f2a298a0dd21155cc761820d54871]) (by decide+kernel)
def stopd7_62:=stops 40 [0xcfb1037a5f201068fb1068bb305345d88041e67d88042b67dce1068fb413841f6213ecbb1074a5db61038ef101d25f080e92fdb08347da06c20fb4f91ed3dc7b,0x883cb2fc413297c2071a3ac42809a3ec427f9a3e841319a3e90082ec40e34778e988347d882632f90080a93ad0081c75a01037a7d20109fa7d201038ef402070,0x174822bc40a295e2010989dc23217c20106e9dc2140cbb1074e5d]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 324 1748 [0x11ce01670818bd3e36dee73ec847b8239c2a98be1836d6e73f4a29ab40d43a6815610ea5344d3e36cee68c86536a45529f349f2a3e6530627cbcd10cbcc5831,0x1b7b47802ce4f853a8390e0059c0e0b29895a0589f299540201378059c27c016714ce68378009184530026f201670734535603875299b82f07506dcdcc23dd2e,0x6e0d0ca69fa9efcd022781f9843e63ce7f5529803063740ab05d4a6ec5ee7337a68016773761b8aa53e601378102ac8f1c8754a70c5ee8026f090c715c3d17ab,0x13756372e763b8a25d20498e2586e4c286958dc793e091aa62b469f102ac070e9a055843a94c4156bfa752de97eaa53562231c5eac]) (by decide+kernel)
def stopd7_63:=stops 40 [0xe4cb70be0e9b85f0845b2fc436b95e73e3865d886d52bc436995e3a673a5dce1029677881932be7081933bc40799773840799f62056cbb9c2056cfb9c203a4fe,0x3ad018c97680994bb0a90437a75a02632ec6f4d176db23da03ad2ecaa4d17680aa4bb6c55e68f90e9345da00e92ed3dcd176813e4bb6c1a25d8929a2ecf2ee17,0x4db668fb3af345da01452ad0021313ad0025053ad0642ed0020dd]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 309 1826 [0x86578537a4c2d1b53ee1de6037e31da89076e8380306ad642934edde75ac9b84da89418c040c0d9590059d5b49b89498e306edd012356d28c4048c9fc7cde3a5,0x1783101e300e3001e30ac464ea4b28cbe81562bfaca55f511ee918f8d5afd5e14dd81686e815603578535515882bc0a27d1bc316eea3024300df900ab47b8804,0x59c89782d5a434016773070627802ce140ab086530025c0c17802061781a03e69ea9d4864052bbfc07cc15ba00206a80e0c4f9b94c550034c2235eea383a8c1d,0x37ff397044f0d52b2186e2af0344227c56a180a384f81a203442513f505029d896ab0051c4b800a3810344001a6103701ea235c8d00]) (by decide+kernel)
def stopd7_64:=stops 16 [0x190344bb12fc85da88a87976a1aa165de46e12edb7f217791424bb507c85d8a29c495edba28a578a29a2ac10989a3af21a2ec106e9a3acc64d1764ca68bb]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 72 1804 [0x568f9ea2a8393ef71c9f1ef5114e8c9aa8aa234389e2c3152e244d5e6688d5e43abe5c1c309715a3e7123862f7370874787471]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++stopd7_7)))++(((stopd7_8++stopd7_9)++(stopd7_10++stopd7_11))++((stopd7_12++stopd7_13)++(stopd7_14++stopd7_15))))++((((stopd7_16++stopd7_17)++(stopd7_18++stopd7_19))++((stopd7_20++stopd7_21)++(stopd7_22++stopd7_23)))++(((stopd7_24++stopd7_25)++(stopd7_26++stopd7_27))++((stopd7_28++stopd7_29)++(stopd7_30++stopd7_31)))))++(((((stopd7_32++stopd7_33)++(stopd7_34++stopd7_35))++((stopd7_36++stopd7_37)++(stopd7_38++stopd7_39)))++(((stopd7_40++stopd7_41)++(stopd7_42++stopd7_43))++((stopd7_44++stopd7_45)++(stopd7_46++stopd7_47))))++((((stopd7_48++stopd7_49)++(stopd7_50++stopd7_51))++((stopd7_52++stopd7_53)++(stopd7_54++stopd7_55)))++(((stopd7_56++stopd7_57)++(stopd7_58++stopd7_59))++((stopd7_60++stopd7_61)++(stopd7_62++(stopd7_63++stopd7_64)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 stopl7_7))) (LA (LA (LA stopl7_8 stopl7_9) (LA stopl7_10 stopl7_11)) (LA (LA stopl7_12 stopl7_13) (LA stopl7_14 stopl7_15)))) (LA (LA (LA (LA stopl7_16 stopl7_17) (LA stopl7_18 stopl7_19)) (LA (LA stopl7_20 stopl7_21) (LA stopl7_22 stopl7_23))) (LA (LA (LA stopl7_24 stopl7_25) (LA stopl7_26 stopl7_27)) (LA (LA stopl7_28 stopl7_29) (LA stopl7_30 stopl7_31))))) (LA (LA (LA (LA (LA stopl7_32 stopl7_33) (LA stopl7_34 stopl7_35)) (LA (LA stopl7_36 stopl7_37) (LA stopl7_38 stopl7_39))) (LA (LA (LA stopl7_40 stopl7_41) (LA stopl7_42 stopl7_43)) (LA (LA stopl7_44 stopl7_45) (LA stopl7_46 stopl7_47)))) (LA (LA (LA (LA stopl7_48 stopl7_49) (LA stopl7_50 stopl7_51)) (LA (LA stopl7_52 stopl7_53) (LA stopl7_54 stopl7_55))) (LA (LA (LA stopl7_56 stopl7_57) (LA stopl7_58 stopl7_59)) (LA (LA stopl7_60 stopl7_61) (LA stopl7_62 (LA stopl7_63 stopl7_64)))))))
def stop_x_7:=toC256 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:2576=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 302 302 2576 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=2576) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0xc28421763021e3f400c087a801810fd18c0bfb02665f8cb078fd0032c1ea006583f460ab07f701332fc6703c7e8019c0f5003381fa3380a3f860ce97e30accbd,0x30c1ea006183f460a307f04c8c2ff90c2ee40c2fda09997e4b6d0bf681b257b44c5db41878fd680061ead000c3f5a0c147f021810ef082665f92d842fc2262e,0x430c1de26660bf25b305fa6305d8c3c60fd0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 707 305 [0x4235c44ec2a07505e22dc42044388f594ec47684c4202887143473c6703c12b4a769cf2879c92c8d01dd891e722178237f02d442f4ec12dcd72816a217a760bc,0x7ecc6330b0ea67dd80e212d261446548b3e08e0b1ff42684fb07da10782841ff3190c100321c47bc8dba9a287134e739e086f10da5234d72591a038bc4723448,0x5208b71233e99c0d0b1e8a6259f43399a144ffa0d89a8263283da0eda6386f07112cc6540ae0fb684c3ea446b98caec868d590433034cf94450b9ff607fb6b43,0x132a42ec4531a49210c36545d797194129da5099543450d798c42252ec071b4d7822dc3da09941187848351eff822ab3ee56d6b47b61962d20efba84c6610d1b,0x88935fdfb1d78630f0620ad44241663281da9deda5a4b8b6c358d3ef6eda13460b1078c88a651255281d486844240a86c854a240643119506bc5c476412835a2,0x85d7fb03ca7695ed0d94c77692c46a42c3a89d80e36821ad27afa897c98eed2588cc81a7b7655a231d7863110816223283ed94970b0cc7efd88a4539c0f13390,0xb692e35b0cad6eda2304a51d115910299dd8854692ae89e485468a2143399a212a476450e51ee2282da2bb4c7072584d495d8804bb6184d41922e92c48648622,0x6bc1a4691c822abb6]) (by decide+kernel)
def stopd8_1:=stops 40 [0x924c5d920a12ec900187aac4c5d850ac2ec62c3c7e8018b0f5003161fa33f176584ccbf25b2c5f86c962bcb262ec284b17630b1e3f400c2c7a801858fd1890bf,0x63ec28451763028451f63051e3f400c147a801828fd18a8bf18a851fe305243fc604a8a3f53522ec2869176006523d4605795e38615e38617e487b49f241b25f,0x1ed144f8a3cd2fc364517e2931763052]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 644 384 [0x7a94dd8568815b45008384dad15c5326a20409f4bb2185128efec367689d4961d44ec1104ced12139910a3c88b4ce4fa5342e94cfb21fb45318783492c8531fb,0x109a226840794451499286c6d25893c82760399a22fd42b4178845e220b39c0f15c92fb0af935c86229d440dd890d44fa514c13e940323445304e244fa413e91,0x4ec5510222989a1dab6885522d262f4537615d85f0442bca2f6b696e089717b155910bd1445f629721cf1005a098e5b8392c2d66a215190be1335c966687682f,0xd151ea34fb4685d42d5092b41d426505881428c10a2517ab70985b5106f2622598c0d10aa49311ae63281a2298f9e28f292d25c9b4994a696b5a28f3369ed0bc,0x325bcdbb6a5eefdbed7b067a86c0501a6fe109dbee820a16b4563bec26c4ca4516ffa569ccfb21fbb2ea4ce883d14d084430988c4bec4262868d23753997fce,0x498af921450bdc820880c81a551074a3af5b3a59d0997d7b940679dd88b7a89689a1346ba90c5ebac81310822eb2140a2e78240a9d27b457648772ba7b45fce9,0x2040584d4d10afb25bd42611e6fe3bcfa22dde94d0be3102ca0af055d903b4b7418e220e9475eb6755d9dfc1b71344b40d0]) (by decide+kernel)
def stopd8_2:=stops 40 [0x967a80181b27a804c58801898f10030284f10030284f5003031e8006063d400cdc7a0019b8f50032b1fa0800c3f540c2f400cd47e80a830fd043051fe2885c9f,0xcac7a8018c8f50bb0030f5040061ea006503d4028187a80181127a808830f50033c1ea0021461ea0066a3d4054187a80229187a801842e7a80183da7a80182,0x187991ba0861e37410c3c7e8c3da8fda830f1fbf07d513185e9c1f4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 682 447 [0x37c8d17b178fb7621fc4a2e9092f5d2822f9311f4c62433e97c5e10e88d01c19b90298c4d1205e213b01c5fe59c51c7822afc95b0d23b519b748bb509a10fc45,0xb82ec97703bf5d24a49b71937232524ec8c3c9ecd9e74bec8ae94167c6c0c8215540620a6c1b718bfcd44528e882a0286cc62f92ec4ec0713445f113408487d8,0xd9d24e4a892cee33eecb417dfb4add36831cb10a3cf48512c56e9b319ae2079e22598ca17dae7951429b2fbf7d68565a4b8c367b0550188884855de506dd38e9,0x9f74a73ca053194e7950d19c772594c669d0e783a88965a98d9c109a7da06850c6ecfb40d31944d3ed11436632d45d6943615d98fdfbf7ed7bb21daced776fbb,0xcf0874276207456eaf614d98c41414175e6fda762db5691a2061a7575944974d921261498fe3a50a08e0896ec060f3c0a636776092ca6339ece08a73ca0c7725,0xf0eba7dd17b58ca902d6c889d4eecbd63a54742664cb922e4bec56eb874dc1746681d20649792d24c9904a2e7bb0a6c40b69f7480925a4b39322553adddb2e83,0xd0a217a50d140d143873d44284c60682f43305543731bb047758eba747664a1b058e8f4663b13cfa853d9b23454e86c1546f81177d9174a1674dba2f6a59407c,0x7625ce21be4c98296d7b42832a45415526dcc310b3a89beec282f050df0a0c3117613551154]) (by decide+kernel)
def stopd8_3:=stops 40 [0xef183765fa6ac5da6645d85da62ec1262ec10c4c7da62172ec7b531769852cbb0d94c5d850b22ec10509760860509f614242e5d8f68509761b21425d8c3d58fd,0x4ccbf38d1fdbac7f1931bc64c7f6e91fdb9c7f043052cef2df185f86cd62bc106c95e3763f86c8dd97edca1b25fb718fe1b29125ba4386c96e70364bd0430364,0x4123f82a830ef29b1fc4cf517f50]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 595 550 [0xe863764b8bc0a4c4d15c4d099ec45ea436ba24b87149492e8cfb45f275112e1691a0bc97a6f84474989a276e5d98c09944509a7665d98d0d10df10bc298c862,0x90e88978153b243a84f45049747f9796f45f487749613cfd83a5ee5e812a856a5aec4df094e93f64bd492ed44f24bb31d494ee3284a74451088a2284d3c12ec9,0x30485d445f76130163b98cd725d4a650bf5154c63db25304a134f648632988a134f5c8631031349b483a08814df088e93134ab48bb522ba2684c423ba225e220,0x4974df7647749813298fe4fd40df7642f2411353592e09d5914af2995581a53169084022175640d53f26f6985f098ce21d591022ca6ec0b46d0ad42816426aa5,0x439b34f585335c97ad028f7c74b598525a685ef8d6b118ea231cf70698e31d618326ecd310f64895a2752982082f04400ea0dda4b8df08ce80bca6933a1a2cb,0x2f060b39c17a98e1bbfdd4848d0497805a73885d088e8bca115d04167383d4c6221dd82f40b02a32341420e710fec895e84282189050b102031e98d2bc46e4ab,40]) (by decide+kernel)
def stopd8_4:=stops 40 [0x3fb778fe30374be1990be1990bf6ed1fc61a2ec10c347da00430fb15f1fc10af97f38117ed810c3f410c487f88185f880430ff4831fd2047f043351de33e30bf,0xf8599a2ec10599a3ed0020b33ecbe47f2f9045fb7f8fedfa3f82a816677b7d8fedf228bf1c166578ab01667f542b32fdbdc7f2b3b05fb7a8fede63fb788fe90a,0x3205997ce023]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 541 510 [0x107e7aeda77f3a58c84c18825349ae908db0453a18483820ec594fe75d8aa630202c4c201cec1a98d03504979ce1106008030bc41206040d4125e6b843f80a2f,0xae976084898243c2f034a64c8092c24242c120e198bd107e3bcda598604858210c8ff3b41d0750984f0ba83187a1ac91635d27d08f32175f846f822ac4358d3e,0x1a044980214c2f104438213cedd3ed42f84c966b808df0265f060447a184259e3b547d45f2725e4b88fa2054de92f25c246c122e17b7c211c4d73fee95f3f1d1,0x81102f059ce0fe397211160610b672eb38124e35ea247072e5d9917ee4b82a6048d8245ca7f4e044ba184898243c10ae74e88248c4b830062f25e123e1899298,0xf591a36924694e34f28154b78385f099ae896a9b432ec42fa84c1621dd6341136017881109a04398994c1086f08c5e04d8e9a811c608b754086b21a226842178,0x7d0264686e0ed748212b408c3093306e125e053ed7489a1b824c1670346742762bc8725f517f10344aa229849585f50191a2115442f06710bea0c3a01041c12d,0x42f02620402fa82f420816739b83f8e5cb388186530093302b0606e83710f504314530092f27c5]) (by decide+kernel)
def stopd8_5:=stops 40 [0xe62fc674816e00674b77031fc5046f1411fc9be513e4de789f26f205b937802dc9bfd17656a78bf4456a5f95a902dc015a96e5f63f8225d2fc012e96a4ba28bf,0x7b80ddc0f6007165bf00c5f700c5f9c58ffc05103dc070147b84af02fc25780a3fd45c7f517145f8ee057a8a8fee0a3d8ceca27df0ce93e33a789f4433a4f8ce,0x40381ee038063d80700c]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 560 589 [0x9ea2987b8168b47046da820940904095aae08cd102ca7b471fa02e5392e89608c74c0d21ea09f4a6068867a537c02d260a2d41405a6cc64b04325350a46889a,0x2205c27112e9895baccd12d6b4982c132e0515c5431fc2b2ec5ec10426235d0cc3d88b704b5d0cc3d8f44fa44b7a834e26caec551ef382d023bb1084538f484,0xa088589ae0a1d2ab79d41a0bdd837696e10eec1155102125520396d3dba050e1f4add60fc69944ad17625ad69305866099d68a6543f4a0897b4424cfa068afad,0x8d14d44aa6a22dc83a438811ce02f2a8116e43b2f57f1782793218848cd1022d44532c38287013792c11545fc4dfc11c05bb46fe840b8c3a15e9d0294cbb21e,0x1c498aa5092a3206884944835440526329d43522204a248ae081a63034494cc3ab88e24c0529d90eae24053154a134440520694e4552203450eaea02942e7108,0x15102202889ae901034fb40b0acd3892ffb442a32231c3abbd2029]) (by decide+kernel)
def stopd8_6:=stops 40 [0xbfa385eb878fe801703edb702fc8647f219045f87df02fdc347fe013e5f7009f2fdc2c7f05c0f1bee123f864f02fd102e06ff00812fdc1c7fe02ce5f82e040f7,0x16ee263ffaf85efa0af2bc77a2bc77a2fc919893e48754bf25eaa1f6e223f8ea962bfd242fc17a307784cfa2fd22c7f91e8bf683aa5782f410eff4c0bf091f45,0x3d0d28a3ec467d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 435 608 [0x1cdfd29a2059618a25e37c143a04a663061c1687a268aa5302a7e9d3b040d08ba586669d19a539ce2040d1e94e9edd02764381a148826a2121a7390740aac10a,0xca140202429220ae14e2e89616cba7608da76f38846387656d7b51c142997762041565325cb0e4bb01e1c47aa18fe529a0fe219187475501f9c40923a0a88b89,0x1084086e16f09728391a2feec42043702d2de12e5107234372f3a824ba9a2a80e0bfbb100bc104381a4b8a1e986242b352980da9f1408e707b405e15d8897912,0x7f674ec409d8914a654732a3dd08fa229bb1085a0317f048a751545fdd882d442fe26880d39c6a2298bb10fd29bb1028da4420dc3983a9a23709704a1690c4bb,0x2a0a040df]) (by decide+kernel)
def stopd8_7:=stops 40 [0xb8fee2a3f82f5e0fb331f05d915fa2efd54ac75faa8c8fb05eaa1d60bd543ec9c7d176294649f331144f8ea8a2ffd0af07dfaa828fbf4a8bff4a851fe30228bf,0x54517e386a4af7271fdc947f51db05d8251b2bdc8c7f7211fdc7c7ff590bf71d1fce547f0472a5f82f468fb11e8bf100bd1fee363fb8c8fe3ab58af043aa57b8,0x72e3f9cb822fd4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 396 623 [0x11fb2f1578ac4972345609bd448975103b7b38afe0c405d82edd276210344538f07067111a1b8283a4422041d7f121a4752ec0606907481bdb91a2371b791fca,0x50446b83140680d2374531fa0fe276297822bc4a6556280d10ce224083d307f35c4cf5112e207cc100c480d19e4b830125e06889781b82fa0fe25131e1d942ec,0xbc0d17f1762059d31a1bbb1023713341fcd76715bea0da068840fe53062b78092e534844bc2de0ea081b98e968391a2042d0340642133698e0a868493e6e73d7,0x3f89ae16cbc13b31cfa0ab29979cbc4d061d16a229950241aea0fe235e9cbc3ebb21c41207f05d94e5e0842e0fe235e9c]) (by decide+kernel)
def stopd8_8:=stops 40 [0xf72d1fcccc816e66600b7333144f821572bc55cf17e8855cbf157205b801572ddcac7f157145f921572fc55cb15e0897cbf004be5a92f8a2fdca47f0435268fb,0x2fc2545583fc854517e23360b7f960bd1d60af1d60bf256041cfb4960bf0412c1dec2c17e12360b73960bd273205b802732ddcbc7f0932732ec9cc513e489cc9,0x524b07f9168ab07d8ab02667f84ad8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 422 627 [0xd1627915411154d15d247070444b2a8445301c41b82bd14ea03a8a1c4578394c0d21ccd11c02d10516a0a02d36632581450e1ce210204ac86225ca605e63f803,0x4e09ae10e28135ea0ba88f787d608392d18cd713b1219c440295a55050dbce56fb8276a5a8e2ec974af299558bb0a0206828e20f3d48a6412298140d2289a8a9,0x444b250fa532c3880b44030434c1034a710a0680c12010071044520869888d0dd544542f6a7ba06a4432245d102077345fd080d15c50901a2fe2069af5044269,0x89e404aa3d186e217f058a0440e81a91f4891fc8d46706dc05f521c12dd7382a96e2f4210804484068ae2069ce25]) (by decide+kernel)
def stopd8_9:=stops 40 [0x72fc158207b820160f7001ac1ec003583dc06eb07b0051f2dc3582f83582ff7582f947c7f042ac1fe1262ac1f62ac0839f62ac103dc00ab07baab05faa1560ff,0x80560ff5231fd48c117e1f760bf7371fc27ec17c13f60bf521b05f39a8fe15360ab0a9b05d84982b07d82b078df7331fc326c17e8815837c206c17ee623fd816,0x7391fd002b07db6b05f88b05f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 446 628 [0x680e090ccd3d4410e25aebdc40501a1b93751e8c5fd21058140e03442fe4381a7ba10038350de4d21c12344fa50d29c4504b710221a90783437443522686e0b,0xd4075040d100505a2e90344519d4a725e5762577a43323b730eae639064186650d13d976201e1c5504c6090ccbb15c1a98c21c46335dd90e08848e0c332e690e,0xb3dc8a265c1ea409245120914e881265c18c64a332348776098e9c3dc10d31991a03047767bd4451991a033348704b7a9ae211544ec4240ea46f2069ceec4519,0x8882414221b94d0392e4b154f712100f104a299144bb21c4c691b48a101a2b8d4571438efeec1148688e639bf8d3d450e2110c5126f420281dee222890a0f03c,0x1d90e2ec445527b8f6a094c81a6a4b88901a0505a3b9634067b84fdaa030a031114948d0dca21053bd2]) (by decide+kernel)
def stopd8_10:=stops 40 [0xb8a487f84b85795e3825caf1c12e5f923cf27c90bd97e12ff8bb17b2c5784ba42fc104b983bc26425cbf097e45dc80972fda0bd95e0825c21de12ec0bfc960bf,0xbc10bd95ee8a3fba18fee823f84b8c097ee7e3f8bdea2bdcf47f17ba857b9d8fe08f44bf0412e28ff14a4a4f9e78a27c5ec517e28f44bf097545f84baa147f84,0x400825cfb1012e5fba48fee8e3f8bdd62]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 502 644 [0x913c82a88424485220712c6ac4d11c15640d2538b1a23894e2688e2668841689a238854710fa46888966a46325a84eac77193486241c2509318210240e469ee2,0x42720e12a498c0d10ac05e13948e3d580bc532201f4e8a08294c84e452b43f04204453034420176201048a622dd41762234471411bcbd23c929808aa09f4a606,0xa231a382210e0881a2051c0f91a219828463c4a194e0daac050ef4131288ef074080b48fa31e3d263bc114c552dc78ef0709524c6843bea22dc0d06a8cd10aea,0x1f14068284729888b6081f505cbb04a48d24baa8dfa94d41521f15e2169d440e21260688e207e2c4581f35c962198353181f1550531a08203414ec871114e8ea,0x2bb3c048564a6ec5024d414204e068840827d1b6a0a0710290f71d45f9daadad11345515310]) (by decide+kernel)
def stopd8_11:=stops 40 [0xcc047f301045fbae8feeb63fbac8feeae28bf1c26e57baa8feea63fba88fe089fcbf27f145fba78fee9a3f84be42fdd2c7f3991fc11cc97e12e68bb0412e68fb,0xa65e9089c2f411c0877842a52fc83c217f80216e13117627a10bb3810f1fa88e043f4e04207a803810f5007021fa71817eebe3f89b9a2ec109b9a3ed0021373e,0xe06f96a12270b5382]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 600 651 [0x3bc5509a0340f051d01a08243411344081544081f04420988907c0b40716f9af26ac0fd5025513144b8daae287410accb12226824b88288a62214911dd8ac1a7,0x26ac3e022b88674068ceaa2b881a0ccf2aa229950241aea07c4069ee0688c74d43321f41f40fd446b94e4b034463a6a0790fa767d872344331bf50981f422dc4,0x3922162a9f609429ed083c1420ffa23f1944080d143abb3bb05d88a6016a7c0614e0ae2688a6036a7d090087ccd15d20262a1190fa04081020a5394116f81a3d,0x98caec86a3790433499c4d0a67d14cf646855508ba4c8ce4c62291743633046328942e7fd81feeed0dfb318cd7b18f29d412342a1ed2615d912c99f1102c7fd4,0x9284351e48224791233e99dd8818f45302a33e867762523489ff44773504c6523412ae84ea2f9af930498ca1968255d31c37838896632a057072ae84c972446b,0x350dc42263901550dcc605424068bf880bfe9284836c7856bfea30910ed97252d5b46b63e2d9b4bb45f6d2ae945509f3247]) (by decide+kernel)
def stopd8_12:=stops 40 [0x70bd0470bf5271fce102d401c2d4e0a2fc11c08769c0928fd7c7021fa7021529fa41e7021fa7021069eb80e043d701c087e9c0988f93827a10f938c0bdec70bd,0x425a84889096a71917a08e17a70304bd39e0bd093385e8429c2f4e08397b50e17a71d84bd38a4e5e9c20d2d701c2d4e622e4e622f4e09e972704f4bd3828bd24,0x3e082427eb01212f7b09097a1be2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 630 689 [0xea67c10ce26891d435a4c4ae8497267c445028f56d09936c98c1c965419f075b4264d926335fea28bf820e90b5a147dfb7bf52163287a133a447e32d42d442f0,0xfd4fb4993dc98c4712bb21a95a404986519f4ce0687dd8f4533d8219dd881d41374992a498c45cb4364913510ba250b9ff63381eb6962d0da374a4e72bd8c794,0x24cf1a1dfc77896e51d353da9a13436a2b4ed0dd47d3a6650adb1ed6bda09168bcdbf691749baf4288266dda671d26590a0c301124703448be67c514cf60685c,0x6a561220a1134f6bd88be821e0ce0898207442f761304080d544537608ee07c49792e81be84068168da4c12849318bea096a03486d366310d855501a25a06d36,0x34547c863762a3e431825a80d26b4d98c410aaa0306d2b50d69b12a3e71a3da5b6a805ea8b9c6568146d017945498c44288bc5513282d12d2663028bd511218c,0x7f23e944c9226828152b284d05e14a751546fa01709880afa50dca3da754c845920df1434c0d06d2b499dad6bb05e20686e226ce84505eec17b3d417881a5311,0x229fb76146a05b8e2f204a3e7fe852b29041d7d484faba4a1e25fd13d4a28990344ec4805]) (by decide+kernel)
def stopd8_13:=stops 40 [0x878f74412210f7084265b848b02dfb04896e0824421de122c0bf041054cef602a65f86f8a996e1222a65b822110877908b02fc244844b70410484ed0824328fd,0xba2081be7bb00df2dfb06f96e1fa10b7091645b820912dc244304b7091f05b84984896e12210a5b84888396e12350b72131dc244516e48244b70412210e70910,0x2163c77a20858ef085881ce0021639c0042c7784485782081be73840df3c7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 603 742 [0xcc8fb12283b9a2fe5a89d80c1a7420345710763437a85a7504975345501c17f762436a3b52d0dd47aad2428209484d339c15012508648920967ea207550a1faf,0x85fc10528f2a287db768697bf5143487a133a447e32d42d44a0d0412909a94e48515427a64df2366941c838577263764b8144168daec3b4a75539deba20692f5,0xfa762ca11b63cad3b79a5b45e6bb534bd0a2062da64f325385a8a18aa1a5020933bb167c12299ec0d0b9fa836a283904c651b436088118c3caa245f5051120e0,0xfec3621141498c12a9f40f89a14a7282a8df0463a60da1f426880d15c433a422880d19d3b153d45710a8405a9630509a20a807ebbc19c26826d7621054d21ba8,0x3f2999a685d1ed0a324284328e9119f1031342aa624514cf750a3502d1f945482a5673e281112282fa84ce911f62c94445b68a91452520689d96fc8142e7fd81,0xf46683e8f94cf521a0a3e43c8f2995ed1222d1980968d9281e56b4a33291e0680e0512d453a22448a1b820e9479428bfb102a35d3a86e90836c79da96f30a08,0]) (by decide+kernel)
def stopd8_14:=stops 40 [0x2bfb0e0877f60410cfec0821de1124cbfec1081efd80043dfb00087ff6605fbe0d32fd106997e1a640b7001a65b800d32fd80fe3b63ea41fc2169477be0858ef,0xc1181fe882303fc230207b8008c0f7001181fe118243bc86c2303fc65c217e32e1181fe40f4cb7007a65bbb18fa386f1c3ff6044ff60c127fb102dfb002dc704,0x9302fc10460678208c0ef7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 811 786 [0x770f11af504c7f4402d15648afa094c48bf885d59202aa1b98c3ed516f456b22bea1094749ae896256b214dd9444a04ee25523c31bc0820c6b27a08a74449411,0x53133f1dc1118e7398c47fc12ab25183f11af504c655926b92c11023187963c89018fea2a53c0f2ac90c7b063b8c66b92c66631ff42d00822a797a0639a8a904,0x65780f0cab156486418320c194e0ca35410d8864f8326c3fe30c69820f0c97153c81926487e21268323c19162347fd06438320df50a3c10f0e70982a884a2a5,0xff0332c19760337c20c8b47d3a83f12f70109819b61431550caa884d167c1066b8334c199e0ccb156486438321c0880436208331c19860cbf065d80cb75b0cb3,0x3c0d32a09113a8f712aee44c2e93111a3fe06698330c066f84191e8fa60fc4bdc04267d1095fc80a54ede90cdb47e575ff040ccf0b865f8326caa0645a9898d1,0x6b234b2248d29caee53b35aa835033ad4c14dfd6730ce7067193b10352bb90ce716eec40d4aee4338c5bd4426fea0416f4c7bfe0819ae170cc7064f9e8b68832,0x833fc53034142c9950c88422ac931867d8136d42ea4ffa7907219ee23c26020884c658f28cd033cc4e21998c5098c35a0c7a71aee7588a619de5504a5ee25772,0x6106418349ca9a0d2301a3e4a989a9e5ed592414a5a1a3651e5b1421a2e0d132774170d07237010cf74300d0f20c8f530d0b02827f53cb176fba1a0e23c50681,0x27fccb4fba9ffdd06d8f106a98353c190e2ac92024ad0d1718e190e54c486a584351c1a86034fc0e1a760c83069b834cc7c76a792ac92064ed0344c1a5eb61a5,0x68591bd4c8ec78681833ec0645805c356c83707a1aae0353c1a860343c019160c8f099dfa9debf952f523c33fc903fe221ab6aa9fd4f2c1db2e816c78a110d57,0xfa191e13486ffbd0d6306af97d483c52fe212602c1b7a6a80d530b86a38349cf429a577ea5615fc8]) (by decide+kernel)
def stopd8_15:=stops 40 [0x5f849b027c24d817ec041cbfa8c0bf601aa5f85ab02fd1302fd8662fd8102dc0302dc0302fd807897ee9817ea87f54c0bf21b605fbb3b02fdd95817e32ec0bf,0x848c7f242465fc80857b40928ef7cd021ded021e3bd1340877b40840e7680021ced00043bc93408770bb8dec1913ec1917e09813ef9817ec02dcbf601824fb0f,0x240021fe4820a3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 763 857 [0x41a23e94d0bdcd28dc4605134483cbba55cb24e0782ede193498c04520411020636f16ce0d4fa5421074bfd41608c507ddb394c83d5f5ff4696312394cd41613,0x478253a8841a8bf820d4070a95c7379497bcc4b25e12f6ff9f60859784dc322d7bd6448c66f6345fdd85007067fb4ee797603976cafa22e790dc54eed9a82731,0xea2fb946385ca1eb39814890dba7e390751814ddd225468a144fbea4a2682ce5d5233683b685be24bf662a945ed28dee0d27bbda4a81672fa9436e9ea6df63fe,0x70701697d2a017a2fe207101603b1a1b94d3b1276478383382674a680ebfa04451e94fa1440bb7889a27fdea310fc9f3b9402f0491231bbb1a532a0a16f13420,0x9dc9d4b8824694d1d4fb4c2896f10235a2f1690745d8351be2c0d154c12520f4ff8097acdbc39cc60220e6092219e498d49a0bd35505d440c41754ecb7b39446,0xa16dfb062d2fdbed430a0680e2da16de5bc1df7f41021080421df32147d853dd4973d851f600f51ad178b483af4fa0892b012cea375509a3154a7505d47fcfa0,0x92d17b62d560685972827b42edcb63ca65a3b692742ee90d250a069d11c0b0c42fb04730b92ee896a0977502bb699c0d0b0fdfb416c3c8660b24dd2976937404,0x7c747fd02af0b61ea9d28d69521f8849af70c07e0a31f9c26a3fe9503fe083d5051f6f4fa54844e50f4267154c68c3e940d1fff679d10907a4bf89130618]) (by decide+kernel)
def stopd8_16:=stops 40 [0x41477be0828ff441051fe105103dc004147b800828ff082921de21a1051fe12a10bf0950828ff0db1fc36c517e487043bc9020877841272fc904207b920010f7,0xee00a16e10a16e002143dc029496e002563bc004647f820010ef040021fe12817ea0217f10215e10317c10317e507f0850bf04103c4ef04e821de01d043d410,0x44087b800818f6001031ee0026e3d8a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 1051 932 [0x860fc4bdc042624347fc6d3b583bd6c3034f7050c56792aa213459f05e1df756d5ac1ddb49ba5374044021b105e9d29eedfb01dad6b563a58b7ad273a7ba821b,0x1cd26442116e63fb1e5fa89e4ca47dda53597e9adc88427289a25fc0735a914798ca147dd4d680f142fe90f49fb35493e940f2a5fea161a0347fc2d2b583a51d,0x3d3ba549e4fec7796e7b496b235a5b6544ef5a45d51e1e50a22fa7b6e4cb292a8f2d8e5bee182e36a37013b436da85135c7fd8f09fb3c9948f1cb4a53034142f,0x85a0da56a5a107446b47bfd4efbd4a970449d114763fec795d93f6793172ea770918f2a7823f67930ba9dbe4aa5d49f8e5b9f725d4ddaa5d2ae98751bf944a14,0x554ca0a067336955fb616a03a2424b39482be6b72a04a1ff8f29940755fb6ae506a6381a4bf338290447fc8fa8368397981a738142abfba80cbd1d31fd88d731,0x127bf75f2af62059f4a9d7a2d7c3cebd74cd9c4ed4410524e5ff22349931a1ff8f2994d79515d820aa33a044b6191050039c75dbab3b9af9b0cd432f4f64e516,0xd2417509cfaba190afae7c7334931c32d3110bb15c44d124457a2a17a1395fa9d4c9a1cd319fb5eebe84d15d1a8c88504813987273f26ac8e0f35f762ba318aa,0x2873f23de6022ceb3e258b51252727204dd49dc424c4b3093766df175ffea24dd9bd26be63fbe6138d589d794c45e92252e96612053dbfe204a60abf5112ef4c,0x30d532d87950f1f2f47fc8ff65313411f7525ce964445de257212020e74cfbf7369274fa96e9223c64d6d255499b272c9399926dd4b749e82479f8c956659820,0x607a5a57cf67b1210285b49b5209c34acf253524a5b49d72503d57ed95f03ca139c148ccc63fe4781a038127504e8eae4b6d2a76d12742764f3a93ba7acc9f55,0xefa74570497dfb0a0b39bbcf3b22db5f285f6055513d19d2dca528cecf7783a144e5e6d5945f64e52ba4b5f5e2c9416736b9e46557ed94bf938e4e4257092fbf,0xb5f762ba318b2327bf75f29ec7ace68d3c84ebc2850bceff750f928e4138e9b96430649c22ed7c471d2632fb74b81d43a4a0796cb50427a98ea57fdd44141db2,0x2a2154e6ec419f24e1f7447d72ec4731fb0bec2a4ec57415fe5e6f3a1c1204e8249f2ca31295b]) (by decide+kernel)
def stopd8_17:=stops 40 [0x8097e8820809fe89da4bf0842b1ce108323dc1042073820840f71ab1dc6ac216e0025639c004647b820010e7040021ee002503dc028087b800811273808810e7,0xe3ca10bf4410cbcef0c90857a20c90877a20c9087fa20958ef441191be8810433d1020877a20410df440821fe8821e3f4204097e8820409fe2023fa21012fc20,0x821e37c2e4217617210f1f614e10bb0a70878fb103085f8f28f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 1120 671 [0x376085f8427a98c439c21c62be221be0421b64f6a2574227da43d1c1e460e9f15f418ae110d75b1f695765e81a7e0270caf020260315dcebeec571f69a98ca33,0x8799021f6421b6e621ee110f303d671087a58317d6c384c2186109b57c3c3c21de7af34abb20a95e4317c20b6101757c361c834ac04e21d613de98fcef34e32a,0x8d6c385c2f04abb21b36418fe9624318c20be101b57cc7e778271975e8448c088f84446dcebe21e6133bbf21d4e1117022260cb70221e110b088384220610ff0,0x81b8407c156693e6a7391dc946624084089bad80c044cc23b8cc112f210c73d0d9f27819c627244911254f310830831907c4661686112b0893843cc0907a7831,0xad811573b04188a9888e443d4c1e4e0eab0187e1114f08a58451c2286113f02196109f49f2211623b9576440d4706a1aa065f832ec187e09c92e444ec198ee60,0xa8771112b5b11030ee21a6048ee445bc95b398ee3310cf3d0da32301087083384330d888ee4116b5b0459c021391acf34224e10ff08b18457d27c886db981a08,0x24d9117f066bb9d4e74516688f2624911730bb01a19bd117b2b0369c9e0673b1c91a444993cc66168e04ee222ee1022ee4a5890f2b242845cd504352c33c9624,0xea0b91ec88436ac8c4330d80bb8cf447b208cd804c72379e623525c9119708c988f6501e5e0eb306218463c2316118708c195bd0354c1a9ea8199e0ccb062181,0xa3011b3242ec9da73f1fc8846bc235623d27bfe060fa34902f5d9f23f9294d08d3810f23ccfbd11a308cfa3c519c89f9f0319d1e233f5048fa51a2339a826331,0xa57223967a238e11c343cfa7823f67e30319d37c88df91888dd86a21423d33e811b347f233b4bfea349cf8a111fc94d1bd4a9a33f1a4a059c446dd1fc8eb4fcf,0x8823764f1731f4910cc6f81a7306a3d9a11db27a402c11f893a823ae862366a8a3490cfad7c719a10cf831e08e9a18ff91a4a4f272589116e6329a11cf083ccf,0x353dc9024a337b29ca7791e45da9a8840623e611ef008eb8111d30079980311c23d611e708f18477c235600d570f4311cff861182f6def1fc959bb116c048f19,0xcc11bf23a83f10cc26aa4813cde84a923b723525f912070901b99244a0475d204808e190223fe11fb08fb90c91235046bc233e0ab70d4d7cd06139db90bdf491,0x32048abc1120f2b7a35359ee48134c6684124e9240911c727a18ce9c64482c234654d0633a3695ef204e7d9d4e6f671904f8da471ebdff7723c1a9204d4b6ff8,0x824ce0b3e081436c1071988de543125b911ce6312c986242e114c112c520b424260502bb628680c2b46f233ce72a05c333e43a84e63a9204fda681ff23e7394,0x6fbb116c40b8f1217084489c88de55e3c10598e6e4b72235cc6ce2446764351bc8231c48cf893d067108c78fcf890f87a0b31c3783889663121b5450c546f2aa,0xe680d19c31f7910cc]) (by decide+kernel)
def stopd8_18:=stops 40 [0x30410ef3731fc1042843bc24c21421f6ed63f8a4842f81040d53bc105a843bc215c97e56e10bf1d708578410f2f926c7f087ab1de10f3237c1043c67820878ef,0xf7c12b1def823237df020867be0410ef7c0821bef81043fc207397e1027cbf1c51fc20e297e0820609deede3f8209e0ef08183e0fb22b0857bb68fe15210af09,0x824a37c3d4217e1f610bf2a71fca9c217e38e10a]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 878 1159 [0xf792c8480bfaa7382efc8cc4019f54014f22831b5e8033e24e80bfa183b321da31e8eee405fc806f4093b50067c2456a98e7ba56029e0489d2e15e8ffc37647a,0x381c40b109a0a77b68180d4c70067d0c10be219828d78f426638033e08f044490c247ee6200bf8123b00cf90246e1233435de480bf8019f68328c7122f734bec,0x1a03017a3fe47892b8a601a6125373124b0aa2124702053fe03f111ce63129803d4124f0ff88a71e3daa05821bc1ea098ca60e8dc881258925811c955f125892,0x241c01475496d5ccba0707fc049adcc499c2034f71267020d442ae08ab014f0312634323413776092f81e88171f507e0e225ea084c0d19d0821125b00b3aa13a,0x354f78710895dff0126f0aa1380b389740e029e0606e0818603f07118e1304167b8092f8971a60c7831ff25cdc4b7828fa237a80e0b394c146651a91ffa86f63,0xfe807ad5f19fbfe0e8f9f0f1052a73faf80f5801d1ccfebebf6c449fc24f6a8293fe00f58af838d2cebc6fe73e2f4c49dd1e20ce67d07db154112732a824300d,0x9a4fc49894b84a4d5115f5ba444279f8b7480e391ea2a894d35f9f04a3c2afbfe23a9f939bf881d0097918c5d53128b0816733faf04a1cff88941957c6a2b7b,0x2b3095784a4c9e80bf875e22251e02ee4176912ab095384a8c253e127b026520baed2ff80ff8053deed24b7d36d19a094180558ee238df1034562b83db0f129b,0x275007fcad3baa8258612bf00699094b84005fc807fc0029e4257612b7083a380bf8127f00a7aa6b56807fc029ea8ae9a391bd9017f6bc4500a7815525c1c571,0x22596552be083b3e7e18095f1a29417cd78bb82840ed47bfe807fd5f471578d34258e40e024633e2095f11ef4f5e3511c413a007fd6c014f080943810ee91c04,0xd103b4ee08e86f82a826bc4b3d1e84b5c25a60481e88afadb350504e2c5b64071c8e1afcfa38657c1d67cf7911e180fc10097918cd788967813ea408025d52be,0]) (by decide+kernel)
def stopd8_19:=stops 40 [0x60821a3bd0020875a00410ef6c0821de0825c3b84042b84020877080857880410ef1c08af0868bb4010bb6c10bf1010be092ab1de1253237c1049467820928ef,0x77b410d147fb40952fc40fe48417e4a413e4a417ed0715e49a0e3bda09397e49a103dc934007b926800ff24d051fc08215e3ba10bfc810be17d0410ef0410d1d,0x641ff20a2fda2a2bda2a14]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 1135 1204 [0x7097195a01ff00a792380bf904e25be8f403fe014f54574e74ebde99017f0ee81295a029e10053c242b83a35e02fe403fe112db54273dc014f297012c3a83f8f,0xdc44fa20e0fdd8625ee47da657745f53a61ca1625e613447a83f0053d0c40d4ee08e8261af07e00a7823c407fc029e12ef09758034d5005fc807fc029e4712e,0x109325e982b578f970422cf7a600ed86de6ff35dd6967298f4516458bdc886f071b89125baf282999a69773e85e3a01773b0071c21998c4d3e8c7fdaad1f440d,0xf06e26161270e86cd23d1307199d1299f55a398091b6998626064faf534c026f54425bed603f13b04bfc7b897d810a9dd60826359dcee90c415305ea44ad2f7,0xba21327000df84c8caa3aaf23a604f3131f533e8f5aac0d0dc107481f3b0c4c6c55745f2ba60cbd13e25389298041e8c663a993a401bf6d12262e131300a1213,0x295fa4134709a184cfcd4c81079bc971a5c797324736406fcf44c0d2435f4412e347c5bb6ab0020f099d840d0059c9099b84ccc265e132b5300d3252ec7b775e,0x642a5d8f6eebc74129ba2f8dd2fe50d4cd31273291c972d136709b18cba69d36e9d744d7c26b6135709a98fba85d15baf1d134f09a58a6eac6e97f26fc9c1297,0xc01d7544200b388f137300698132b2109b7918e8014714d0033e1e880bf877014f09b5850ec7e274be90767913230983b689a84f9b3425ce516e5a1ba8fa601a,0x698184bd30341373009998553dd54406801a60612f4c1002ce0444dcd4c12eb47bdb76806984527745b3aedd4349d585d2f64868132f2130b2b46389bb84bed4,0x9f46aa3ad24c4ded510ef51002fea8029e133b2a84e01a656284bbc9adab43a49499d16aeba7509b5868ba0e074bc9218266e4261e5627b897f8155121137300,0xb624e87e29ec89c184082d5eaa009584f710226fe46201ff0254c034c00cf846a645535d325c133e0376286801c7544204c681ff041ea8a0e8bdd74b9904468,0xdb04310028613c318e277e13bb09db84ecc91a7720220050c275e109d584e9c2746139f2139b5b13971389c980711a792271e400a189c4e2c270e0052c84af,0xbbe89e9a180a5913fd07eac04df1fe9ee1b803c3014b227f563a7c4f3c09db844e8c270e040bdc884f2c7d108420052caf044ecc273e8602278e4aa434638263,0xc2865b014b2b03413e31b89ef801c4f1d0f569014b084f6c09df85c4eac271642cfa27aea8280f27a802963dd2ff8e2869080a581e9313bb09d385c34ea4109e,0x5e4e0b13eb08c4268c13e70b4b18200bb8036c08cd6bdcfd01f711a1b8380a1900b6a64fabdcd4014b203c9d02217f42029607a4c13c309d785c34e64fb504f2,0x985ee8100386107d1080f0411092b4bdc46805a140306e083d5027fe1713fb09fb84137f6cd2262e427e63344614c05bb04fbc7d2982e27d646e9189bfa18221,0x6a20070c2be811]) (by decide+kernel)
def stopd8_20:=stops 40 [0x16ed00503dda00507b800bd2dda000c7bc8005fb4a05fb4505f85e8fed0317f21d17ed003a3d450f793f20513ef9a0a3fc529597ed05103dda00147bb40028ff,0xda15b97eee23f9e1ef27e41e27d1f47f6817278fb6814e5db40a73c7db41032fcc0c7f446065fa2904fa2905fa26878fd681025f901ef2de4102dc00f796f200,0xd02a4af9016a5fb42b92f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 719 1281 [0x5ad10552dfda02c1108b57d4015345a2c684fd81a20070c2005dcf6bb1180fb109ca0b87632f401c354400bb96da85b608ca08af045f17ec249cffd2d2a465b1,0xb1dc66857a6364a621dd1fb9909cb6c1004dc215ba024e63645c4014b2313401277b11ccd11c0b44c72a3d406802d2b44fa95a5ee8268d213b041d2106d173b,0x2c9c96fc094bdd2a313401277b42faf0052c1ec1646824b298ca3ba3e5ab1dffc01430c6c95a93bdb19f7522140fc012731d2503448e00a58a138817511e184e,0xa18a266647b6d8cfc5904a844b401273333e2cfba84e23476ce94413815a028e009399794b6d8151f852509ca1475a3a99592b40127023f83213942a282193a,0x43ae552ca2027e4cc4f3a9ed9d6ee802ee100286560cf4a066ee21f74106d9d4400e19331ad0f655a9eec43ae552caf55cc651dd9977436e89b3addd005dc9e0,0xc6a0da795229e519b4128087daf7a868029640fc9cd79ff1c116068029646d0c80a5817512bc466b2884e0fc11ac4532a3420f0036c1f76a3bd4400e1933b7d4,0x8e3d05806d9009faa4331caaf0040cf4a75118c45436c21b412010f9981a21080f46688e8598abca620050c219b432ad9a1a006d91b452cc48d109a142bd4742,0x1280306a8221388168c410588aa0d4260b4cc42c4711120582d0ca9f88fa52aa6bc66168b19bb3d39100386463a305820608c7004fc0b00db04331c162083511,0x14b141c01d754280c1816ae2088]) (by decide+kernel)
def stopd8_21:=stops 40 [0x5d803092d4c24517eef320bf9037e5d8aac82ec556417e29b20bf1120bf943de4fc8944fbbb8fed03ecbf4971fdf4827df482fda04f97eeea3fbb98fe12720bf,0x200b7099005f84cba2fc904c97e577289f2bb3c4f95d902dcaec016e0b9157ca5176fb9177c8f1768b9177c88166039166039177c851764b917661628bb24616,0x264816e13]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 660 1329 [0xa21436924d78bb8abd53069651c41dca16a5634b28e284210ee96388e29f80b014b0db69a4d6167ea1e337f4029610b86b2993ff68f4e2204d60e00eb9141c97,0x9fc040c080b1999755bb11d0f6240ad46d34fd8ae8a04143728975a1eb4825565dd016d248ed541fdb4ec114d2ca053b9af0b45891a5b0097083f288e53118c0,0x80da8aba65d47223a2c0ad102d34ab073f803ae9725c280eb81ada8801930241da88010320aba099755ba4475d8568b0075cd34895681a4b8b3075e3bdb42c65,0xef7e4a247fd45ee1c07dd9fa8a70f409ecc951f381418741ee090808eff6e80aec40280404fc0280b4d8933c6268513426aa21dd2019308eae5ea200a1cec20e,0x73fd721450e9dc48e05b62ee50a09050f711c4a069f3cb38735cbf2cf385028ccaec872d4486b79d54d7771294e5663b8adbce16d9aff0485760c38510ee0019,0xe724688e051fa501103ea20bf88080b98127ec40c3763bbb102c413040cc45bbb1033116f5109b16d8b413b94051c4dbcf96af6cf2d36d42249d5ed3bd3a0147,0x1108119d3327f0ab516e9e63d5a819bb88850f6153c8d055c77669683da8b74f09ded0b6c67fac802e60f60b33447763bebea03d4270a93bdb19f]) (by decide+kernel)
def stopd8_22:=stops 40 [0xc60ef4458c1de5881839c0163073802c60ef4860af099944fbe09927df04c97eefa1325f84984c97eef61325f84c85a97e132789f441324fa20992fd1fc264bf,0xc1ee005183fc52430778868a307f84a982fc48c517e38c15e487183bc9023077893982fc910307b920060f72400c1fe485183f8906d97e5a5183bdf163077963,0x25a3f827460ef00e8c1ea085183bdf0a307f8a2060f70028]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 711 363 [0x24705b3121a9f889554d78cc05b3123446688e285b311084f10f94724ebdea1a21f281f93a79222c13d0f9a89983af03eda12b9c69e4880b1980887c82269e5,0xb08c15a7098b8568c068229029dcd780b142844fc44244711a88e13f4426a08aa887711ea84403c9e7f6d0acf81ea4b88acf81c5d497a82b36102d0c910acb85,0x20b61e430575c08c374c0add804373c2ba6b62b9e0456dc2b960dcb0ae38860680e0ad9815c35b0dc7215bf06e083a48c15bb215b70ad997d1142b42b5e3715a,0x5ef243f43ce24c57ac97d8687e8f70519f43b8c02201f5105fc444250898af38578c0c3050d2381bbe101474aa0aefad8adf8376c20283eda6703415db430dd7,0x2c46161f0b0d923010ed70af38156b073890a16170b098160f0b05ad8b038580c0388c57fc1da615e302ace015fb239ea086c57dc2212815785b0f15f301d9e1,0xb857dcf457ac53156f0067781f8814ff7b829f60109880d1109161f0b09857ac1dc68687e8f70424c48688848b0d8583c1dce867bd4402a189b4a39ea2a98c4,0xafb62c660f4613fa742c564858bcaa0bb11a6d28540d5108b73181a7d41e4e97f7a87fc3e873780f162b25fd2387f61a212ac0d0dc01e1a21208b13816230b8b,0x20592c1e00b7e402b6e0591d6c4202c8627150754b714f701cee462af40b7615b30b1f9232d878b1d845f069c498739aa0b8b1991ba0341637540e6f09f79182,0x11c16532b80b2b80d39c594d510ab98c757108d7258b278058dd53ea77b6a5c4102a1ef7039fc8c15e2c9e1715bf04ffdc5ff13415bb09a2150b16f5039ec8c5,0x9c163b8cd1d08b1d857bc8c76c04cd]) (by decide+kernel)
def stopd8_23:=stops 40 [0x20460cf4408c1de88f183f4204c17e7463fa23a32fc1103073820060e7006281ee014183dc0443073800c60f70025a5b820060ef3140bf5060bf8860af0c60bf,0x2a4c15e12608c1de94e3f820b53077982b92fcadcc17e3ae60af4a11fc11e3067823c60ef0b93c60fb0a7305d8539e307d881982fddfc7f0c93057a20c93077a,0x1f02307784f982fde0c7f0418260ef7811fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 878 1348 [0x48e859ad50599d6c05cc2016630247186902c4009baa08cf5721d198e18b3190af42b8609ca8e53165f20f15f302801732315c30b2d902aee27b622802dea95f,0xe04660b21857ec08c608fea4802e6118b4385a0c0b31a999a0b3f9022cf6402b6616770b2f927717abd59059cc53ab8029e6750571c805cc1ee638060e166f54,0x31a300bad6c5a7d5102c9616033d15cb1e9ca09caae632becc5a6c0b4b8057fc0fa920b0585a4c8c572c2d1e03d02b0627b622802de004bc63a95f168b04e2b0,0x79c019f3316bb08c574c7a322b260e731c46300c1c2d6e16b308d1c582c2d5e5510b55ad8b538402d3e23415cf0b4b847a2d46f4a502d16102b0e1a94e73d5c1,0x92148c586c2b7616e32b551dc1016df05e70067ccc45aec02db616d72169f2303416d302d9e15716cb0ee22ca6a82c1e15b72316c70b618169b5b1f46405afc1,0xdb23dc186088575c83ed891887e4e52dcffe51b3400b9814200db20f123448e2dde66200b98d69e8017308087daf662682dde4f00db5440682dd6013f0b73,0x3123400db01a2467b99f66268901a0b838170308e20b7999bb12316ff2021f6bc45bec17dc019f33133416f35401730b7b848cf71ff66085bcc99885bbc0a05a,0x62e2e1e8350036c3390c168c0036c0b89aa098c162050db042bb60087ca1a40206473820297a1d46609ae4b05a1a8911a23a114af15d70b8795a0170b05f7665,0x6218b938153b738033e0598043ed7a004fcf45bcc434aed92e0b8f9eaa9cf0ea0a317230aa006d90f6182d18201b64810810040c0b059c5c7c082c40e08b8d89,0xa174305ba82e7e005cc02e764622902c2d853885ced6c565c092c5cdc1382c420902e6605cbc23a05caccd028087c2f4f5259a35e01b642e46013f0b8b9e82de,0x8aa890390c0d3dc21c42209710acf80173038028e25a0725c5d4c0802963dc45d4c6b0725ea00b98462e9e174b02e76a6ae0e217470b9b8453a0500b9909ee63,0x2205d8daf42eb60164f00b985c56fc2ebea802963dd5c7fed8bad84805cc02e2bbe175729f938a9f8dfd1caf883ba3cfc05ccb5823]) (by decide+kernel)
def stopd8_24:=stops 40 [0xd0460ef0466a60ef0468c1d6801183ad0023077821673077b60460ef0490c1de20c15e201183bc38c115e0a51833c14a307787d982fde147f1c73057be0460cf,0x5485f88485f08485fbe2c90ff445921fe592103dc016487b802c90ff5458af0d12c5d897962ec494b17e20b17c29258be78b2c5dbc4962ede1c7f044ea60ef17,0xf1a90bf0d1485d868a42fc4bd217625e90bf12]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 767 1360 [0x9841aa5690efaf176f155c014f5b123447a94f0ea0fed81a2414012b2395f8622423a7341fdb177157882bbe47400b98aae53142ed64ac4711767155c014f5b1,0x18629f0a04de2982045dbc85d9c85180a59201470bc585e1c2f060177f02ef61777022e8e05c9c2df6462dbe116bf0b398198b2b86199a2b25ee9919fad208bb,0xe0bcf84105016704a4a33e88baf9581a1b820e900b7ba18bcd816e30b8b63859dc858dc2b4e35c33323c80a12179706e2f261216ff07ab23d178f2b16c30ad38,0x147003ae10bdb8013f2422b25c17b30aa85e74f8bd791b315af1deda13d17ab0027e172b0b65859ec7df5e45e3dec4a30bcece9822f4e0dc5e8c20569c811592,0x5e9c2f2e560c01d71ee2efe298028e974897177308bb585d8c0e90b9785c0c2462dce42d9e167f10c17a30bc995a31ca2f76177b00eb8a62692e0eb1ea0bbb80,0x9048d15abc791a53154a6221789a21dd12e2f8e47a94e9f17c35b534d7d4a7560824b8ab0075c430051c2f7e1344050e17330b8385edc2f56462dd616d32390c,0x51e2fe605fbc2e2fd617e72234a6268ad5e3c8d2983154a620682fc6109884810009d801777da622fbe560686e083a402fb6862fae05f4c2e2f9e17cb2a94e4b,0x30305f6c8248905fbc0305f4c8c7e608b8c038249976217eb03006b603017e302f9e40f31717ff4953513dfff98bf385feca983baba013b0be59217f706e083a,0x98445c3182f030569f8c138608dcd0c0fa9fd29a13d07d690606d0c569c5347301237b12218172b0604c6e0c07aa53180b54a723482fee57117df2a94e47917f,0x256f4378032635c60fc20040c301ea616f428034c8dc060fd5298a57ff8307618372402eef5a7d79468718c19b9a010354180b5340ad3a982d581a00b384f806,0xc9ade8033d8d58b48c18570230a6184f10c15af0ab03400d30300e8c5fe6b8c198604c4b183f53634401a6060fc00e9aa96f041d2460c2590c238610c30c15ab,0x534ffd58817298200]) (by decide+kernel)
def stopd8_25:=stops 40 [0x7b802c3427f8e2c57bc7962ff2162f8f54816e7aa00b77c90bf49e0bf093485fa40d52fc2d5217e89217e90816e01216e01217e903c4bf7490bf2490bf5490af,0x4a962fc2545163fc90e2c77961272fc916207b920058f72400b1fe485163f9f11097e88884bf221205b802212dc011097e40684b7003425b96203427b802c342,0x28b1ee005163fd50a2c778868a2c7f8]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 717 1541 [0x6e01430c118146fc6209fd8d0ddd830de100698420187312981a00a9861ac30ce3ea0f273dd638913876f1030c6430be185b08b568e60246060f01a0c0f8b4c,0xe10663183b00bb801430c138a00a988f04a75108350dc10415bc999bde461ec9010984017703099e80db8616c30ee187302a67fe04260613d2c610dae02eec63,0x12cf41a1001430c1595802ee021308220c47bff42e6ec10601098461bd3f8c338999bde4188b7fe00bb8185cf406dc30be0621c3106ffc61fdcf5c614c896308,0x1a65af505d4420185bd4d01cdd0218971f418930f4a76f35c3989a2015305eb2f51a1f939ae63cfe028616081a4fe30d62626f69101b70c31b9eb8c2b912c6,0x4c4080d218210009d8480054c083d50314617189f0c4d9eafa24689f46214c5513b2a95bb17fe4bcde922e3fe098f6f5cf8c5f8ba88c7765bc19bfd29a05e86e,0x801c3203418af023146005dcac45c62ec268862ac0c5bad8313e400bbb98b8c59aa27a4fcc629d0d532dbb8c4dbff4080034d1e02a60418af0b8c558629c3869,0x305002a6176202ab0109a7e9631400a98400bb91a1fa005dd5044818c7015593c17005dc318610802a642c8d11ff8317e02ab023b88810057c00e190f43600af,0xe1002ee186b0230d6a82315618e7031c6b631be01c632c319618db0801770c3380619c218d70c538015310c2d8b8c69813ffa8af041f80c678632d0691e09ce1,0x8d114e3c18f316c5c0d14fc116068263835004eca9a78c7788f109e082d01a00a9863ac31ce10845313486207e09ce131548606881a8027618af0c758633c319,0x1718cb0c89b2d18f70321eb6321618cb0810190704e805dc9e32065b68c7f9096c5ea47882f827fe31f618f701a0b8c7991b808c778]) (by decide+kernel)
def stopd8_26:=stops 40 [0xb808858f7005831ec00b063dc06e2c7b007912dc05e2dc016bc7b802cc8ff0400b1fe5a817ea0b17e58317c58317f787f00e8b1eaf85163fd10a2c7f8a2c40f7,0x64963fd116646fa20458df4408b1fe88b1e3f4204b17e88204b1fe89e4cbf1951fd10ca97e88b0ca9fe588323dc116207b802cc8f70400b1ee00b503dc0282c7,0x2e4b1e3ec29cb17614e58f1f620658bf7951fd10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 824 1587 [0x49d4ea213457420536157861c88b88b09c1420ae0d3029b6bc19232b8c8faa03191b018744322e6ced48f1701533774427802a60b5c3a31f6288131d00bb93c1,0x8651c0209909a2ba00a4c245a4e3576bf90ca10110ca1864fc327619370c99864bc325605212b8149aa009390b8c818b90488272ae8024e10054d1f4c649d500,0x27ff529823ba1033b098736f209015357f209012718fee0676d7a147894ba406764329e2988054c810093aa225de805fe86211f4a71e024e31f9c0bfc8c652c,0x65ac04e32ce2ae95f1963730157029b6bea00939d98fcd4195f0cad8655dccd7a54c5dc652cf45089de1aa65b173adffc432a629d4157402761784e8ca38014f,0x5c7e4100a4c0c4e09c9ba2197f0c71865ec321619570cbb817a8024e0340127545510cb9810049c0b9a134574090c8b8641c530a71f90049c014d8188c20cb78,0xa2e75fa8024e19ab0334e19a30207a80049c0526191b116938d5dafe4128415c1199f0ccd8665c3326198f0cc58661c00938106020980a4d50049c0cc180644c,0xc0cdf90cdd810cdb8e6866cc85cc466cc0f59c42323e30e6de3f23346198300938642c335e7a05fe062f04e35fc7e4049c0a049de97753f998fce05fe470696e,0xe5ad80c0671c87721ba0cd3812019f209c400bb9d9cc19b3090c918c29b78f48819d818ccb6a26ed7f1e9012718fce0676d7a0798093866cc267033b0c718670,0x68263b3f51a013b29fea006d8015363b28674c01b64a69d6a005ddcea08d406109da8900cf918e2005ddcea0a4221dc66ad512760ce7ad9f6a005ddcea5500c,0x596298ceb916c3c0153084f103f09d534f860ce98427802a6004ec094d1a40276408054c4fe01a64202ee157860ca56f4017700596004ec0304017700286a6,0x2cb02630040c84229c3a94c01c320153001b6453cf802a6a96c054c869cc48b688f7620067cece7cc191e301d12780b7fc01532875004ecb5f1c6611f0c0153,0x4c682009d87b0c51e84013b026382c6a43121031035004ecf4a686d823024]) (by decide+kernel)
def stopd8_27:=stops 40 [0xbef81163fcb07397e13e58bf21f1fde747f2c183e0fb79b1fc2a4b15ea5a3f849842963ede647f2c5725f95b962fcb08797cf2e3f963cc8df0458f1be17258bb,0x8eb0f50028eb0fd147145f8a3fe2ec42451cbb584291ec016523d8774b17e58d17680b176d8b17e5a53237c116946f87a962fc3ecb17ef3e3fbe2cc8df7c08b1,0x213f8bb0428e5fbd08fe0051cb5002]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 505 1573 [0x2a6041c960ced81400a981ea0303406810054c080394c018354408841382c44a2007a94c406896bc4d23c4268900cf88d116dd91e802cb2bc798e0b15c010303,0xdb5e1393f319af0049c22762b780a9901098049c8e2af0ae9140246013b20054d4dd80e8e009db5e10e2a183d437019db12e5bc8d299ae0c1a94c1070051c080,0x1a94c025dafd7a1a2b14ec48554014f2b4704558ae0eb9d14fc05bfe02a600b2c20049d85c8809d8279fe1728e2a82269af298009d84024e015308a633be4009,0x62468338e5512a94dd80276198811dd91e08bb10224029e8fa9af140903d10024e30a902cb002764138bc2a51ea009daa6bc012722988a013b08f0cc69009381,0x83633d619e30cc0d01c8d117ea0cf3817888d067bc06889aa880440790e0b19eb0cf388d0678c02060119bb0466080c0d218210009d84068ad5e3c8d2983154a,0x2a206a231ea2fe350406286626890b019f71304160a01370b1aa86c19f72a80d12d033de3624cf1880f019ef0cf9]) (by decide+kernel)
def stopd8_28:=stops 40 [0xb3f1e60167e3ec92cfc7d0afc5d9ebfe2ec425917608424bb242125dbe109587da2109587d884ac207980109587980109587d92109587d0848a2ecf5c424bb,0x2fd108b97e22e40b70022e5b801172fff322ec17e2eff4a2edf7e2eff05b977f8f1768bf177fb3177f8816603f16603f1764bf176f967e3ed12cfc7dacfc40f3,0x4aac2fc108b95e22f28bf7c22e5f88b9e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 547 1662 [0x4d11c412767d11fc9797aa851344ec40b7f47b8aa8815b809ae6396e6bd411080f116e539e6b92ded034071342d44012e120a7041795d884290808eff6e81020,0x5fe2018ddae0216a0843888550aec871550b51438239ced44b01101e09694a735f2d25880d109a141202a33b21f2d1141610e2201450a283e81e538145f3a3fc,0x7116ff4022828bdd08e029d88e2140843a063f21a0b15497ce17dbb21c139c168e0882a26de741ae054610b4eae0151866de70b7f80c76d715c0d061c28802a3,0x6083f28cc0177541450a059e46505c400bb84512802a61165313407109cffd14d200b3c21dc5d8a1c1f7408aa204b5d8516b6b5a8e7d05003ae9714840546874,0xa36f42568b043b45d2d8b511a530175104e0689188a71e02914c0a208a9e8059e4010980054c630140ba8866ec8f156059e40ea206a0b129940153541a88a624,0x43446dd234b70985]) (by decide+kernel)
def stopd8_29:=stops 40 [0x609397e4961e37c92c207b9200b0f7d83faa145fac1440d700b051ae0160a37c43560a37c25560a37df2c146fa25828df582881ee0160a3dc02c147f925828de,0x5fac0c5f8678feb033cbf00e961ea496103d8900587b6c1f966c2f890e586792584466f925824e6f925840d7240161ae4802c37f60be4b613e39615e4964a37d,0x19e5b805819e7b801af2dc100587fc458]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 743 1694 [0x7827f0981a29f8055ea9bf8aa9ae7fa96e216d481d2dc1080a0a055e9fc0f16d02a3eed4b74ee890553f88d6278015783ca22f8f69c26542c0521345ec75a168,0xf882eb1e8bd88ba83f11ef50427f441e1ce135ac410c01cf0f447d4202c01cf23748e1bdb52dc103d0502af27bdb52ddd88a858055e1466890055e27e2855815,0xd5b59e053594ca0fc42477dc5ae8084c289020ed762a83f144690e2154550988a26876d443389a20aeccb40ed7673882bb32d01043b5d94e086fe975a074210b,0x4aecbb41143ce8db768094104f3a36dda0682056a40220abda1f61e0cfeea14fa5d681d0842fe20a23d17b67ebfa08787384d6b3e95a35004ad529d1da204d2,0x36adaa1d069c4deba80256a9ee2f5ec7597e9443f0e709a1345ec4583f10eddf7213a0213fa20f0e709a3e85a35004ad529d0da204cad3b4505dbac2bb2ed481,0x6614074016f2042c40a2807164004b8402832052e938088b2852995e8a15381418013324f1267401330417643a810b10aa3388b7286c4235c9616a5a9dd173a4,0x4cc93c5c153a28cecd740283517500a7822a82138ef004cc6b92c6663282c0dcd5069d1317456ce9ffa02d49dc1a71263d5788453017057008fc21e08877802,0x47b1211011ab573a81100506064308026617797dbd70e9416700e2c05060]) (by decide+kernel)
def stopd8_30:=stops 40 [0x8c1ac2fc2e5617614eb0bb103585f081ac2fc325617e8812c37d604097eb12b4bf584191ee096103dc02c647b8200b0f700b281ee0142c3dc044587b805818f7,0x85f87aac2fc3ed617c1f6b0bf1c7585fbe04b0df581ce5fac09f2fd625797e4eeb0be5311fc2a5615ea5e3f8fcac2f81545877a5a8feb043cbe7a31fd61e646f,0x20585db6585f88585f2c94c8df2bd5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 656 1676 [0x6d5c8013329a0da99d86d183696551de9f5069c3685513d02e138ef1a5f0900999034b6e7510047e11cc60da9841388191c3bc013308a00b78012f18d00a7822,0xcc66525e08521a538836036de102803730db589c06036ce40bd41b630278d3381400bbb9820da789ca4bc67f68d498441a930d31adedb34e1b06d7c086d6c3bc,0xdecaf108a751989589497a406e6062689e34de55198b43f1292f05ad0287e8a5b8908444fe2050fd35a5b890844069ceec1b770aa03760db9813c69ac0a005dd,0xa7112f3dc6e2c3716a8bf8d445b8896207102c40690e209a1a233487a8370e4855059b85f059cd71b832fe85505838236fe2582c18709a40b3348741342a8f46,0x7f0e068840684c15401332d680a6fe8c681c421ce1355004cc208b4dfd084130509a0b258815b823737f116e0afe2a9ac1c014712c358d41108235d7f42762bc,0x93da88013315408c7f0e135505804b9020591a141c025c810f4980266044229d440b8ae0ff6fe731a04800dcc034ee56068ae0ff6fe709a1002661093069cd6e,0x6a0b1b9712c45506d9cec4805dc068505e3309fd1ac302d581a1b89f07a8c31b93036e6171b630d9990b1b8f0204a7409d83f760a3345515c1c025c]) (by decide+kernel)
def stopd8_31:=stops 40 [0x39d17e4803a3d490a207b120028f624a851fc4841451fc282bcaf1c28af1c28bf1424e5f921440f7240051ee49517e4885235c900a46b8eeac2fcc3c7f5868bb,0x32dc9000893dc900887b920018f6240031ee4806e3d8900dc7b800af2bc7002bc7002fc58c7f2510bf2418be2418bf25b8be1c1e2578e0f12fdd05795e39d15e,0x900ac7b920400f70013a5b8016]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 644 1766 [0x4b6947a4486c1b433e5094c0d1fff640f3f6a208608787384d27fc400af954400af9020199a43a10084f591a4db76afa2170e709822a8059b83f94ece6b957f,0xf8898fce4fee6d2538f10fc39c26900880f273ea17f140887a4c2b56d12e9285884229c7fd10b87384d54870684d050f6898e88b8947a54876868ca0a1ed129d,0x40256a399543a434872b5145ecb7143aa96e50751aa96e51751a52688d2171e091a479ee8c8636a5aaa2112110b87384d1aea0d4f7a84cad5b59e240bac961a1,0x2f884988a63367a862c12f84d0812d88a60682aff62a98cbefd97d1412851004dc204461caf730bcea92004b8123477fb40af115d884732a03426aa22342686d,0x3689b0a2685040a1de26821b1dd65a22f82826cd14a6068801cb22b0f25f724adab7ad3e817c268fa1eca6868801cb33c4d896126209f6a7ff0050c86d9b4fa2,0x1747788368299a3da05761410222820d4b6539887783353b9c872c9509b2fba98cbefdd5bcf451142a2881035e58e98aa76796b41123477fb0a6acae7af63bc4,0x2a9a15d88662b4e57307b4e089e33d3bbca1131b4a13674cb3f31dcef121bf699a1de84969d12cf4c753bbc9]) (by decide+kernel)
def stopd8_32:=stops 40 [0x48c44bb2015e53922015e73922015e7b8e2053921c40e71c40b7243881ee488563dc902207b800af29c9000af39c9000af3dc70029c90e00738e005b921c00f7,0xfc49eb17e0849cbf7a71fc49c2bcaf1270af2fc709395e3849cbf3c15e578e3c578e3c5f920478df241725d920a72ec7662bc918a97ef4a3f91b8e2bc9189976,0x1c16a578e0b52fdea47f243ae5f9210f2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 602 1259 [0xcd08c7763da7318e4d801cb00af86f0c0dd389c62ac2c2e3b5375200bbb9802861c97038c61c3f08e138015f6af23926a884374e0639c2c264b540918671509b,0xbab0d57872cc2c2e1caf375238ce1c43038561c230b9f569015f2198e49806eac35ee1cab0b098729ca0486d0e478413b22299a071fc20e3981ca30e4f8471bd,0x8866223257301e713c161b27f230d613c3090ee86f2c375e01c4725aacb34375e043600af8724c8724c268900af810e4789d91cbf0e5daa0a1cb7003964378e1,0x8733ca04a1cc70823a45ea6684d079d00af86ecd8e315e162315b79005dc20050cac40057c0396050e659d83766063ac2c3e2a7d230d613c3081cc719a0e619d,0x8bc4ec260ddd84419bba4286eec20057c3996043996034400af9d88731c4748210ddb86acc39b616230e6b9b8931f9c0057c0396198e6586edc35f61cd30b0f,0xe27411aea4376225c439fe1cfb02c37439ee10e79873bc0b04ec553582f0454c73ad5073ad5118c0739c6684ea00af8117a760e718737c2f550738d51020737c,0x84d1089a0551544089821035fe864684caa1544210842102f086844b8e7b826219ac4e881ab7431341cff0e798265562741621544210842104c1cfb0e7788699,0x743c534731d0b21d031547d1080741c2298069908a690b04855114dd881d0308b703440b76253440898221d1ad02205884205e10d14c550070c]) (by decide+kernel)
def stopd8_33:=stops 40 [0x8e0c12bc706097ef663f8e0852bc704297ef623f8e1072bc918b97e3b515ef5e3fbd68fe45e38af1d50af7ab1fc90f993e48524bf1c1aa578e0d52fc2d42bcaf,0x8fb2230af2bc711195e3888cbf9415e578e94578e945f920528df1c16e57922612fded47f2391c5799b85795e38cdcaf1c66e5f8e3d92bc71ec97e18215e57,0x91a2ec902347d92405d924]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 396 1860 [0xd42d406668840c38235830e811ac4aa7ba7605a5335c3a57aa71026bdee03689a73d411115d90e140710840686e268af400b38a6e4680256420095aa081a080a,0xc25507e9d88144346683ee083dc5203712034443a9ee2408423dc4d01a4221a1341f776241ee2901b8901a2fe9d88874e550847b89a034ec4ec09f314cd62416,0x330ccd0072c9020fea0820bd41061825341fdb54948826e6199a0fd2a4a4162041fd410417a820c3b7494a3581a43a8901a5335805a80b5118c0a840d13b0072,0x12e0d152530586f0e4b94c3721e1fba0075c2a2e4a620582c710075c53408af70186094d07f6d0911]) (by decide+kernel)
def stopd8_34:=stops 40 [0xc578e4912bc717f95e5fa38af1c91a578e7b72bc5e4715e39215e20715e487243bc9081c77a998e2fc717f97e5fa38bf1791c5f881c5f8e0af2bc7562bc8947f,0x2d407c2d7e0a2ffe18dd23d45cfe523d7e0a1d23e7e113d23e4cefe16a233f0b5339f85e9edfc2f45ce916e28748bb227a45dfc2148f501f291ea39ee4af5331,0x1f089cbdf828bd05f0bf5351ffe10]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 691 1826 [0xa0dd2049823d1d2b2b2c7d4a67da80256a9ef5098e658a21aea0fc47bd41099f50207d60bdc6a131cc7144a60fc47bd41099ac8d004ac4690e4684c730c5142c,0x33c394e6eef5330c4210842108400e5815a1345504069533dc0034c20c5511ee21034a6842108403a661d2f08420057c14133931948874adcc9bb114c1040a3e,0xe9b8735cac72bc89d64eb374090cddd87d9da8186ea62b09fb04d980243033b8406802a61cd30e558fa87e2231d73938646927d0503f27051ee200a5918e4c7,0xef3860a982b4730123033dbe83f041d537b83a9e0c709fd734d0a3193ec3014b0841383f10052c2903a96c71d477b8ea1874fc3a261d0b2b860296aa098e9daa,0x80b3874fc2097708746c6b2988874e136e04759dce84d05e21d635304757c3ab610e5b8755c7d19d91d37531780af89a4002a604034d510153039b656396642,0x344009b8988d7318219a318ec390ec180d10ebf8c6233034a621d7b2a823aee13eab01cb27604ff8a6243ae6a8901b8ea1a984e58c78710eb7bdcf7298eb585,0x764c3b1ea8aa13408022f03b0e43b161341d7f08025e1d8b541004dc63125d41004dc63135c508026e0142631344090d10045ea7004bc631d835441bc9889663,0xc117d10787384d54fb0e8589a131dc0f92f25c5be6b134263b361d972a8026e31aa83b36aa1d93258c141383b2e5501a25a0763c4e24cf1bb1e9bf8ef2dc3fc0,0x76bc08026e31a123347a21dab0ed390ed18767ce]) (by decide+kernel)
def stopd8_35:=stops 40 [0x731da45b99d99c96e2326725b88c9ed96e6767ba5a88c9ee96a0be17bf0304bd085f85efc1072f6a7c2f7e29a97bf0c6cb5173f85afc1432e7e0a197bf089cb9,0x48df144291ee005523df60a2fc66e517e33750af19b3c5f8cd902dc66c016e33600bf7bba45b821192dc464304b71190852dc46441cb7119a85b98e8ee23228b,0x43455237c5099d237c25455237f60a27c54aa46f8a3d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 508 1895 [0x3dc6a009b8c681dc755152c60a041dc32a80c1dbb0edb9052712012f6340edf876ec8a8463a0137631daf00edb81daf008026e31a40ed9902804dc876bc54b1a,0xde1ce13550411098c012f27627627620110045e40354025e4ecfa37f591a21341dd70ee981dcf0ee59ed3880b1dac4d098ee38770c876fc3b661344068ce9d88,0xf3233436210045e3187dd75048d004ac0683bde1deb03bce1de314e2dfd62684c1ddf07d09a2034674ec5ef515c41ddf2103bb64b1828407d621081ddb2041f5,0x82c780c3bfed621fa5ee2127f441e1ce1313ea0f42c39c26840b05507e8041f7a8aa20589a2a84c0182a98e33a83510cea08efd811df70229d44210012e0101d,0x2303c3e1e1b07a13380f0b858f098783cb582e683f051bf8604c35504433820688b70c1986aa22ddad46148f018dfc782caa20d821e070ef12dded30e477fc66,0x13411e1f0f0d9024ce2148c71e17431e3b130342621e130f0781c40d41e3703c661e2f0840f1e2b25fea431e273d35fd01e]) (by decide+kernel)
def stopd8_36:=stops 40 [0x80dd48f61511dc00a896e2a348b700f7a5bc4a45f86a45f06a45f8a88fe01d523d4510a47b001548f6542a91fdb0517c2885235c00aa46b801548df1463f48df,0xf3548bb046a91f6829176801523ec894117e0a55237df047f7bf1fc11ea46f85cd22ec29e9176088523dcaac772aba45b820148f7011291ee003523d8006a47b,0x8284a97e12a90bf0951a52fc2549e4b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 579 1935 [0x16d52334246d41381e08bfa3482b61835004ad529d233db3feeb8621f87384c4a7d07e2161ce1340209ad2b68214288d594b5d88a8580a35652d76207ef6c32a,0x81a2008bd4e33318f45788453047727a88e63a9ec4d3b531802664c688013713d4012f18c01330f4a7510045ea8062614b188be2126a68536235cc69d89199f2,0xb7bcf3eed4c60099919a33ea73ea1da4f5004bc63004ccec1034c6140a0a00c4c92d32e80da2011781a0c051e9b74031302011780a231884d81a23188045e72e,0x46b98d9d01a20de4c44b31d4e72341e0eab19ba750ee16a0a841d752012f02810025e7cea0079c8069ce791a2fae94ad03e23372ec9a25a4e2103bcea2398ea7,0xea5d125af740dd0d06d4f83faa74497b074106b1095aa8829ee5045eb0347a4d58db0c101a17dd8ac77a88e37c154e2212e7334860163844331be2a86e009b84,0x2be80a981a2c8d0e32cfe8040c093ca2c45b80bc400c61edc5e0d4674630f519d0350dc01db27769cd75aeb3828712c71340b53e00ed943b4e00c5973a0ea20d,0x8d2a622dc4500db02632dd1882afff9fc1efd5]) (by decide+kernel)
def stopd8_37:=stops 40 [0xf1051332fc6944ccbf38d145fa608a2ed2fc517620628be103145f84ad62fc104a97e12ba8bfa812a5f9868ff5025451fe29f0cbf30d145f84aaa2fc25468cbf,0xc517e4ee28be277145fa4a8a2fc8b456a3ec8b5517e45aa851fe45a90bf144f240f700289e4f7544f25f91693c976f8a28bf4c3145f8fc8a2f87e4517ea84ccb,0x4c5145faa1a52fd50d28a3fc695217ea8f7cbf1a53df2edf1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 622 1273 [0xa2f93cfe7d1e9b2bca63d2e8f4af1cfe2116e0a7abcfa5342e03a646e0f463bc806dcffead2630040c3d5ceaa2006dc246131541761518020600db18d002ee4f,0x4c07a8c08866088142f40b1234fa443d1e04f275100828740f4f9188b73181a239d14c178a0025c08802ee04063d31a5782c5e4ad54014353034e723dd82f57,0x15f505a010363402ce4210036e8613461fe016984ec429136740f558370be13167f8169b9c41551081ea70f45eff6eaa0ba890bd10842868c60b09a3344805dc,0x2edd091b1a2bea0b4aeff01820b0862683d5ea80dd84f9d081a82d11a0317f4c68af4ac074c0f558dc1ea72470d022006dc01b640ea43034064396e2f4a688c,0x4fa5342c4034c21543ff9fd8f03fd06e2c4840034c8dd23fea0b04b7403410e26822801a2dc10f51d3a2dc7abdce850eff0123029580e98182adc101c4041eb3,0x81a2b7a2dc018b16800d30840e1b8bb40f6e84501bd4e707acc7f8b040d4160e021b8a1c6a2050b4c6834f6e9d88b704538f0737a884801c52fe234202c58ffd,0x4016987add501dbcb726858dbeff116e02ce047a533ea5603a606211b880c18115fc5]) (by decide+kernel)
def stopd8_38:=stops 40 [0xbe1028bf5463e5fbe78a2fdf34517e1f628be0fb145fbe58a2fc526397e21aa8bf10d5428ff10510d147f886a42fc8bc69451f634a2881ee0069451eef9228bf,0x50d195efaa28b77d3145f8758a2f9f0828a3fc53e897e20a2881ee20a0051ee20a0051fe292103dc00a487b801490ff10548578688a2ec4bc517624a28bf1028,0x150a3fd50a0f13fdd2a147fa9b8a2fc5101a33dc00a1a33dc00a1a33fd]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 768 1965 [0x805899a24310cfe3353ff0074c0bd410401935bd0067b18bf16a1aa82d5bc4681003b7087134111202d301a21141d3dbf3a0626890b7622982adf3f8810dc23c,0xe0019e31a10ef0405b6e7e17c0d116e4684d0b0073c0be894ea088372a7a90bae3359c800e78074c89c45800e78074c20019e31808cfc073c23a82c6a0c780e7,0x74c8dd238622691e2fe4306a0b102e8073c2778aff11a56f510ef034465fa84d004b9d88c62d0878840b0863bc025c0a06de90f49cfddeaf29c7a402f52d9f6d,0x2e29931e6a2282141111f6f21951a0b3ff73f88d4cd317f4d680f142fea18137bec16110cfe324fc287c05018060c27834986a64fa95afd1bd4bb61b1a2bc100,0xe9e9445f13e9c49e5a020e908517f68b505853828c5144a2013753fa70ff674530dc03a314e04dd17ce7f896eaa20514c7a2f7fb7550aec14690bc480d0593fa,0xf6950b2d8883bfcd4ca12d10d3c8f51c5b6f56e75a45d127cfea08cfd083bec0d2e6aa445b505ffd0d3c8f5185277b67fa96f16eda41d4f9fb5329695202137f,0xa523441500fd7780309a10efe3bdcd098083a42145fda12a82d09d833f42eff8b63426068801b7045aec4602213fb05c0401b703da16d823a8a3c9de97c406dc,0x87fd4862f001b71306b48d2cc9a976a005dc9e6fe2150b835aaa16d85992bd8ef8b5002ee4f174b4a8596ddecc9288be0f6fff6faa0a2fed0b144691e8d02c83,0x15454782ab5bf92a4039e01d3239fc0d0dc16510024600625b]) (by decide+kernel)
def stopd8_39:=stops 40 [0x517ea8816e01516e01517ea83c4bf74a8bf7db545faa7d92fdf5d517ea6ea8bfc8a8bf7ca851fea85783fc24d50a3fd50a0d53fc2d550a3fd50a207b805428f7,0xa2fc5062fe30ff18517fd07f33d145f807428f5143b25fbee8a2fd5562bc12a2bd54a2fdf2a2fd506097eabc17e126a8bf085545faa0d52fc2d5517ea8f17e89,0x2ab1fe0800a3fe20]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 940 1767 [0x42346e2ede0686e0e2c43ed6864780c187d9c0b115522118e03e6e3425030a246039e107d8c039e1f5308aa9069f023ebe1e882710f998d0907d6c03a640c2a3,0xd3003110c6a0b94c034c8c045d88a626801a60686802ce11006991bd4a7507dcc3edee68dd8954a6430412344fb9a230a64fc501388c1628459ba01830ed4788,0xc3f061ff23d7d129d4420d437041040e77cbd723efe48073c03a6101b70355806bc4ef7ff34a47dec23054c01d300e785ae036e100a37e3e6c686e0683eee000,0xf4607e7c03a6460fcd81f977313410600e787ddc86d3ba5ea907e4c03a6006dc0d5e10066c138f401771a323f1e0074c87e2dcd028180db87a24fcc070c8c7e1,0x3d470d0b3e94c7ecc2689ff13b24fa21e80887e1ae2634621faf0fd5903d7605a76cbd32200cd8662005dc68488140c06dc3d1c7e6038646801b700e7847e9c3,0x4c103fe8fa20dc100d31afcc052b01d30c3278f04203101a240091929a039ba398ff91e094c7a3f863e83f7e114c034c20b398866868af4ac074c0fdd8dc1fb7,0x5301fcb2562aa1b8388fe393d0074c039e48eb97a243e83fe22c073c03a610e7318088216800d308107106e2c42de4e231c059c3fe533ea5603a6060826e87e9,0x387e1cf411055091b88c298fe781fcb0dbd21fb3207eac87e8c3f06e62c386699c72ad1cc048c0d7640692e14c05d407104e868af0074c8ddea387f45a1154fa,0x66e4214e21604a655143873882de0a1feb003661fe72760ff1841fd35b8fbb87d4c266c83fbe1fdb21fd75bdd9ce87f4ca690e096e0680e1d5bea81faf0b8fd,0xc069e142a702370bbea243c862786e81a780237035f84fb1e0a042948761ba3eae1f3f0f8587bfcef034f0a9c08dc8420140129841050dde00c1a9c094c533e8,0x15fe067e678b0803dac802c11ef5097f033f0bbc801c8800c0ef1a94e011b954414874a995665e79ca240d3c233e9c1b0c046e107ffc0ffd87fddf47fcd4c7fb,0x27d3db939f900987b1c3f061e8ffe400642c177a8efa94e85fde80636578842a96ca69dc8f778aff031b27781d99019f9d8544e4d35153931f7f3d32a40eccef,0xb8fc384801c0b09c807c22f8100d87c6dff8035e20170206b60be]) (by decide+kernel)
def stopd8_40:=stops 40 [0x51ee0800a3dc00aa07b805028f70028224f7011051ee005783dc00428a3dc00ad47b80a828f70045228f7002831ee0370a3dc0462dc046147b80e85b8015d0f7,0x17efc228bf146265d9888a2ed4e47f539145fbef8fe288563dc510647b85d8a207b821440f71443c1ee10a2881ee2886a3dea0a207b801558f7002991ee17600,0x2e4517614e28bb27b145f0648a2fd102146fbf18a2fcc545]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 836 2056 [0x5d90eca74ad77a78a9c08dc91a01a707781298b3a227265187879de73e9c1b2c04a6004cdeea3d46f54a785aef1538129923c3a0d8e10a277820cf2a311df3fa,0x142fb402202279d55173974a6849c4a43c4c511538369808dc27bf6f4ab5d2ada22a702370bbc4a91777dba2b3c95de20d9e48a9a3a23d4046e496995965abae,0x34e74145de92baec76643c7d5069c0cfc0dbe360db672ebd7ee62d20ebbc57f819f99e55d3d8953caf5d8967079c03b3019f85de8400dae489c12dc01b30ef1,0x7422e9975df15d541d15b2c0f3cd3c57f818d90802df073d080634e5b959c45b96a03034e74a694e5b942815181a08840b8d6e5054e1ce20f60895db7006cc03,0xd8c54c776dc172140477802662a534eb5d86d1855d13c1277a551548ce8841ed0ef0a05462a89e14e0f79c77a5ce813d2d21e4679e4a018d81bbcf613a4f7563,0x502e12dd041b75020a4e5d6ea005dc20066c9e0686c0d051bb15455e51891a00d6c5272d4b7293f401e4e283f1dfee8379a33a8d207b519802ee0b3a4fe98a90,0x54d0bc1d400bb8400cd93c511a2462056e5189146ddd81e5e28241c90d331d46903da8cc01774fe2427cfc0440d120189d881bb21d0206c68502a314a690e840,0x23bfa156ff50b9fe90171908be84c5c100b8dce7d55103a4036e11fa131711b80dbaa4309c0f1e822042e28dc475098ba96f07101777da82e086e02c113764e7,0x6203c9e7f3e9272af29c7a40f6a333ea1f93fa401ad84b776079987b35d47519a1f93fa0410880a1fa9fc46b05884e07888495888d68c26268208bea3c262420,0x8d47816f83fc480d154144b74370be21605be0ff420aa8844c747a2f7fb7408822]) (by decide+kernel)
def stopd8_41:=stops 40 [0xc7fa82ab1de0aa0a3bc50f993e4e2289f267145f8a48a2fdf947f3b71fcedc517e3ae28bf1421e5f0a10f2fd4f4517c6423f9908a2fd4ec7f147991be30628bf,0x12bc2a4515e15228bf531145f8a2bf2fc9a4517e28cfcbe317145fbf48a2fc10ad4778498ad47d9918a2fced47f2ad1fcab4517e45e2bc1f6a7e3fa9f8a2fdf9,0x8ac517e4d628bf52f145f8a54]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 593 2009 [0x801ea20440825b8828045df6e809c4060c5b8913821108060cf6990759de0dbcfe3d3e91e2055b8146de4fe84b7420514c7a2ddf6e8618a0991a0b402af42162,0x1077a3f9d00e738219c44083fc20870a1c39c5504550440ebfd4e710ce2220ef02218f0411003873a0410842114e3c440290a1fc3146d24060c550200706dd0,0x70904584fa229d0ba11ce2a98f9d486ade21fe431200d353d523e7a8aa0b4606e9081dfedc10096e8fa36f27f421b75f4dfc402edd3b153873d446b5ce95ea9d,0x3dba03440c6de4fe845b81a53a25f517b841e6475083dc20825fc464383505bb0824c46889a1276106d8823d0ff6a0b821fe2318be73e907981020408d220d,0x216801c441ff3f881011dfedd15120f75b9ac0a070a10f4a71fbfdbaa8883dc5b82102538f37a82225510255044137dfd9d01a0340412e01d4e7421767388421,0x107f8304531207a1b9f6de4fe84016f8826c03a84d0276]) (by decide+kernel)
def stopd8_42:=stops 40 [0xf8ab85f0a94c8df2bd145f87a8a2fd524517c38e28bf7c0851be2839cbf7ef145f9658a2fc984517efda28bf14a8e5faa28fea8a28bf7eb1fcd04517ea8628be,0x1ea01d0449ea0223a3d403a2293c403a0c7a8075b8f5043b25f801d92d5fd47f7f31fdfc47f54d145f87b8a2f8774517e2952cbf30f145f8a345da0145db6145,0x2ec03a3d4100747a807540f500a1d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 650 2033 [0xd4260898d3bc5277abc100708709a43bc0d116eec261f5538846877a5f4073c00c2608860208242778a9c4686a8b78846877a5f4084c00c2690d1538738850e8,0xd5e538f4805ea5b3edbc39cc68109cdfc101ad94bf21e6e03c2aba96ede1ce13421de2110b6e7e0688b723426aa3bc1210070e709a11bfa1df5050ef5ad02c40,0xbdfedd5420c3544841123105e2d0083a42106f83c82fc40265505830c6a22341f8b050257a1de085820097212b7a8877d4aa0463f09a1004b900dbd21e939fbb,0x5041ce0f20cf100d93b058216e1ff521d426a0d098f4fa868af4ad2f711a29c14628838c2418e1008a9fd3b3a2986e0fe5384a745f39fe0896eaa212044531e8,0xb782ff5513b083ec42160d88d731d4870210701a21a60d44710841d0e8eec1fd3738420620ff6320fb080816d7970e0e088965347108aa287834260b10083d,0xf58d81e8e6b6448e047e14425e0c7ae3fce106b18b38210958849c20140ff186b243d0d510420620ff084246211f1b1fd7108d8845c42266b64843cf71d4030f,0x531097a5f6f52f481ea675e7990a78852c10958421074bc6aa55c3d3d0e428e7610a190109986ae55c3d2c424e1fd70a1d0aa2213f109d821370abd44426640f,0xec4668ae42be215b1b2133088855c00c78d721]) (by decide+kernel)
def stopd8_43:=stops 40 [0xf89d8ff903c4bf101e25f88041e27fbac85f824cb2fc13a347d88745f8804e8ff8011fdffc7f7fd1fdfec7f33dac578233d2bdfe47f7f71fc03aac7a8074c8f5,0x24bf0d58bf0cc8bf0bb0c5f820c5f86f05f842862fc36a2fea062fdc0fee0317e18274bf8418bf0dd0bf783fbc0c5f860bf2fc28c317e1af17e72218bf0c71e5,5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 789 2136 [0x59234060b683803060f5718e0a874ea031ade7aea088d7062aa0881826ff5133880d01a0346741ce284207f0a7ce958a2348711546711a8897ab8aa0c392f02a,0x3e8ef10bf885814b813b058d0dcc759250633793f87ad88d0dc5f8224730343729805a2a9ce0812761daec46383f8031607521e5ca62112f1204b69c187331d6,0xc990f8f07c583e0c024e042b2b8fb8fa696fb487aae064ed7949cb5f2a40dfe064ed7c9a53831016f0067921a03005bd0eae2098eff07026721207a22014b844,0x1c8d4157cf857cf71e569da5324ea40ab8123b5e85d6e90f9308f68fd8fb0a4e009bad81a0093827f60b80802de28b2c80c2f20af68c2be569da23bb0c895926,0xe819b90aff025322d3af81a3d5702470b09c036b00c48091c81742bca7b3481a57fdd7c0dacf4091c527280938a3a06d6a837f812385d1ab2b7cc433114c493b,0x1004dc068ef43d2851004dc5f318025ea8ba3b14487cd8154013305a36d5b969674c3a5f5510a2990f973bc0cdd4e4c5856949ca238f1de829c1678099bdbd30,0xa77eda57a49d013301ab8a1405bc50093de9d5fa530f316c87d1804cc06aea726009982d1b49c5cda238f0357215381279117487cfaa7beb483a69d38e97fd85,0x15c0267088016f18c19fdfb4a6820d00067911a287057bf7ec0d100e6690f50033c228b116f474e049e299f401331ae4b0093c2c4c64c3115381278404cdeea0,0x7aaa01c783f4e7b402de28dfe632816b8450c91381487d583e9c1f0e9ee4befdbd0f81c7a9c9849dd675d16923a2317533befdfba6d1d1429702d7276211555,0x14e88d1210867011b6201f6612045bc75eba2843e22f7efd8801bb04ad21f5e124752ba829bd03e009b8c605f7ed021c6009b8f6069efd82]) (by decide+kernel)
def stopd8_44:=stops 40 [0x34cff0e11fc21c7f5531fc79c7f88c8af0bb88578b78fe15a3f89c8fe7763f8027d2fc00c097eaa23fc4d4579c98fe003b4bf002fe5fc4a857aa78fe003e4bf,0xee5f800eb2fc7047f001ba5f80c85f9de8fe007d4bf002625fae1fc12e2fc01a2ec100347da00400fb6c0801fa080243fc05c2fc100b87f88005f880400ff040,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 934 2223 [0x53b6c50576038277454e82db10ef504c646830e28741277111ae6313bb6c118d438ae8023f05a019e087046ba0a08d71480decf415388442dfe08ee1e2198263,0x16634af407dba9a388ae6bd501a034ae825f09a03446b80e80ddc0685a88be08d70427511bf82062476a22fbb104c19d00ea235ea5fe9d90e8e16b311ae0c3a1,0x1f8e778bdc09fcaa5302a3e85a6aa43168a65f15e00dd8a84054238aa07dd846347028b17503e203446b824ba6cf4006ce023b10c563927d2d3562a7023b209c,0x4ce145d1435fd154ffe549dc1a7127ac03e268804ac2698f4e012b8578ac8e4fa5a6ac5ee04ae5ac10095831e9c09fdacf7f4b4caef17b813f875ccd38fcf592,0x50c0e8acbf535f4fff6a4e5321fb60fcb07e997bac5d3ea403ee5f80286070733277acdd13e52989a2fc07ddec2602862ab0fd7575256ac74294c0acc00446,0xae8aa82214078c08ee1f504c6529800f193385170fdf1593a2200a18a93b8849899e5920f5c59270052c0b6ae942a7c12991a21007dd535dea3717e8c65403ee,0xfe2117a066cf040694c1be3b99a7b178173590fe31daf6907493ae5d0997ca0813d802137ffcfd80bb8b3f4b6c793be5e9553077a712600b990b40aa1952f46,0xd0076d0e0c7ae8cf50076c019e07176b91a53fb2999a15a76880feb35a4dd1e3a900ed8068e0e26069c434eec11e87b298010d88d102233790fe72da49d1dba9,0x84678838f8089c5b4205760fa15381139165bbefd85b4ec0f880da56876a5acfa7419dc87f7a2deb4aba65d02bb0044e071b07c6d8849f9a14b8113a43a515c0,0xb90ff7397445f104d54668213a097c4981a0383e75d909d10004b90add76207eebb0a093bbb04276d007c0aec012e10044e36e46139a3273f9b61fe60fcf015d,0x82630054c0b0340715ff93d46ee824ef511d91b3b6c1298801bb090de3a097c26858ebb01c4d0b5117dd94e084cfa53034023333c4ffde80db9dba23289fa8ab,0x1ff0581a0386f48d9d14035e416d8877a]) (by decide+kernel)
def stopd8_45:=stops 40 [0xe01e063dc0060bf3dc28c0063dc006bc7b803910c7b800c71e7b80dcc8f7040371ee004ecb701b84ecf73b9005b9dc80dc7b808032df7062dc00b4ee3d45847f,0xe003563dc006647b85d800c7b820018f75018b70c1125b800de0f70010a18f7001b51ee02a063dc0382dc0380c7b800c13a7bc2005bc20018f7001ba1ee01e16,0x1492dc1002293dc01d996e76200b7010125b808072dc040296]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 1125 2220 [0xcc5bd4426d8d053bc4d04375102475e0049cd2c839388eac018788e9c4746239f11cd80f004bd510aa63239706c030f0025ea84e531dc668e8a59103fec5b622,0xcc8f2c478e03e330063c11e189d11df93d5406810ea75202708eacef00a5c0e4608eec8de91d793c454e052e1deaa27603978108eac8029711cb8778911db88e,0xb7802670067921a03ad801802de0099d0eae0f4016f18c033c88d10478613441b13423db0811387c198c8f5c038084588f4c479e10399823bf27847662708ebd,0x46108f5415707630839b88ffc47f623f711f9a549e647be23ef11f587a0c042b0193ad91f389c8f8d5f23df00dfe064ed789025384d01d7c0d410099d529c180,0x7c4fcb4a3d4012704e483624171209aa2b602de240f18c012f086664064b92d83b3912058901c8c2be47de23eb217d7848061074ba87cb352024ec264429c21,0xfd47aae048e076f67c1cec15f244b12238910c487e242f121589527991ef87a0c036b0123ad921d8662442ac2076b3d24371219919217890ad505c909c484609,0xc648de4494b4332bcf31220091c0e7ea95f246b123382463122f9e88123b43a48b6272457009388f7c20a6af9229aa0dfe631244f243a597992664a993e7999a,0x1cf8700cdc04a640266249312479e91f18979779245857f81299124381124190f55457415f02476774247f123d809c91dc48e60049d2a4f301f30837abf5055c,0x23c885988e7caa00998926c492e244312198901c47ee239f73d12518927c96674922442bcef239b0812981dcc20e8628642493124d9124b890fc8c8fccef239b,0x47121b8902c47f623a373c932c498e0930c99e9a8ef40925f892ec0117892dc21998c4484c9d3844f2f221260da1e9259824af089c92558929c63004bd511233,0x4df231a24db11f2cb48d04c8b22176123a72024f03bb8d83a38449a624cf22864924c48964647fe013311d3818700d5c049e449ae91a442dc47460934c499e24,0xd38049ea98c941c0949233f2a4d946212e01330a9c093c03a58d880998940c49fe24fb127b893cc2049ecaebbc924c49de448ae01330f493ac49ce0938c02de2,0x2f12958949c4a46251f53a9a0dfe0926016f18d4d01dec5382bfc44128d9128b93d00d3800998093d91de78ef2864944d51ea32473278099b5c943c8964a16e7,0x5e4a9e254b003e61053020126c20106a852362b92a384400b78c60ce4a86253f129d894dcaa0802de3189a08310bff9e88d01dfcf520178757400b78c64a6625,0x8e780f0e0753016d893ec49ee24b71255824a31231890ec482624033d25570045e44e4928c0c38094602db2255332b2217e078312798935c494e249f122f8173,0x5c48e6245712bf895ec4aee257312b7895ad46cf323e303079c038f016b912b382563630957c24ab601071ba474bb13224c99383cf2b22186109b1251aa092ab,0x7c805bc4b367a263259701f589d2439c1a4432c218e109f51524b26258f12c58961c4b06763da702d703c58d83ab8945c127f892ec4e495e4f24832246733090,0x219e044946c4a0641cdef3c0f92ef8c604bb625d712e98973c4b964096325c701a12e1896fc0686c25bb12db896cc4b5e480502412b18496ac4b4e0f812d1896,0xd808d90186d01a034ece78020611ae63a89d83ae63059c6d92b381010d3081e3c8274f24871235817407ed8897dc4be625ef12f58979c4bc61003760954c4852,0x14e468ce807d7318241ce1303897fc068839f85d978031e064c0ea888c940c0040d5118c39d04c0625ff12f]) (by decide+kernel)
def stopd8_46:=stops 40 [0xc044d4738cf802dcb04016e00e4cb7006465a800ed2dc00bf96e02a5639c100a873820150f70150224e70112a1ce007ccb7271005b8054f2dc013396a003e4b7,0x808978f7010165b89c802dc0445293dc100f07b915802dc01dd96e009acb5004fa5b801812dc1000853dc015f96e01544b7004d25a8033f2dc00fc96e0806a39,0x16f2dc02aa96e0222aa9ef01a00b70015a5b808815a7b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 609 2434 [0x2f347672f1b45998d169d5c571007de31c38ae8023f15a019e07eb11a538912dd884110cec87118cd70516a0a1649368d7c6529ca6ba03c0dec539ca2a9ae63,0xe07f733a8285aa4da35f194a7281f01d29ce511ae6329c18eeb3c9cf01d11ae637ee88059ae7577b525e144086e153f94a744bcede707ef0bb29d11a3de71081,0xa145052d938e0c31eb89a73c46b98ea09ae630167125e548ca43884018c7e71b59bb01ffd0eae632b59b335d6c908707fb03302d4426c0d10ee33871223a0019,0x311cc66b80e1bb11d106d0a2d414b6c88335f1a09cd740781bb845b84e5154d73184e8dfedc1c27446b98c4ce25344ece7cbc2d060680d08e73ea098cd7a97f,0x13149caff311dd96ca13884333184e510b6ccf728435c009391c203cece602149c4082b92012702398c004fd519e80d880adc0aa0d392f0b4184e4bcd747043f,0xd96c287dd820ad728a965e794e207cc65023b2a328274f3f69b621b603fbf485f6f4048c2a7081b011d954420a82710047e11cc752d8179840b9d887a2696c08,0x1209d3c437c103e03e634702db45be61b03e0548696d06d082a03fcc1144504470da109]) (by decide+kernel)
def stopd8_47:=stops 40 [0x280ad3dd4502dc028e87b808132dc79c016e0140d79ee0022591cf00012f00016e416009720b005b808112dc040796e0223239c044647b85d808873820110f7,0x20016e201003dc1000d33dc056a07b820140f70e1005b87080a07b92980a07b802a32dc0151d03dc004396e0021e81ee014563dc100507b805532dc0282e33dc,0x801003cc1001f73ddb002d5b02007a820090f70170b70402e1ee]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 1023 520 [0x138c64886663a8882ac081a37f208cd16f986c66a49aac84335341e68d84d26407c2d8226a70809a8c847426c420266b20102703e2179911cc751089a7c5be65,0x43ae4d9652c9b1cf429cc64d861dc484ec10599038ee27082ac9e4d7e26bb0221c644a960f88ccb5154112137135b9266e44665664d66020af084d81a57c9abc,0x6684aaea88d8a306d2c877a7d386d12a98364d9ea8aa219a26cf02826e304dbe16f24987c04db610427e26d713698421ce0953c1f199426cf0cc4083e8421bb9,0x65388104621ee255b5426f7137993c4d833664621e60d8cc9bbc8cd0928c236dfca30817c849e90d10c04d38866634cc49bac4dce19af0b51851bc21de1de1b4,0xf760938d89c5d6c09bec84025b03e5388e7891887f89c4c4e1e0958c27884da2df30d81f0270b2a88e21f6255f544f1361383907c049c0c4dfeb6204209bec8b,0x37e273f139d9e939b89ccc4e5e1041a836b619c30b57851cc222e778b9d6d90a6d03376b64e560d939389c8c4dde0271f138f901a088818959d513c361383901,0xb765b274b1393904eae27532111b09b03e16c11391aa209c45bd470244333188274f5b111306c274b2271f0ef271f2274704e8626ef20c74096d92143206d6c3,0x16c113a1810b684081a2108c729c518c9dbc07d789214704176271b5f02d6eb6224619bf04ed6276713b19ef30f8b9cabbca016b3088f866ec4ebe275b088991,0x640604f2e40b84f2604367c9e34ce1b09e64f1e278b01f278712f1993c1aa2112b06c113bf89dec2024e8e41fb682dd380b5d8449c311e277713b9831fc26c3e,0x13e189efcbf27bb3b0990c4c4e09edc4f6609ebc4f567a0c211c4f4e27a313cf856242964f16c308a3844fc304e0606c13c9b984b0e23cf37d25052c324f3661,0x27d70c94890a787b2c3d7e13af0db1818273652303617cf0b638452c225e114304b1625832fc8f4c37f2509c27c713e98662d86a8227627cf7309f2c4f8e257b,0xc0389e229e09fcdcc963d540886fe427ef08cc9fac844ebccc520c4f961bf916c704e4fce4395e6e24725c4ee6270f12bf89f8c4fbe27db2269f11a27abf0663,0x6ce4a06c5bc464fe6018270c0d8283f461e8502e27281312f0280f0dfcf309ddccbc938980f20bf12c98109ca02c21998ca01c14038a00ccbc93ff8193fd89fd,0x2f2647131580a10c507e283b0506e28330505e5cf4849e50560a816cb331153140d89fec4fee27a313cf89e5c12cb8d91eb8e6e44a34b9494139b292823140f8,0x354a7047a638286be4282f734797942b818cd39b2b9f2d0a2623041863636ce28530338e662266c61416746425fc020846351bf51ae919814278a12c8a11c469,0x6389e92f6be46a31723d3994318a17c8a16c141b8a0cd2f40fe27a16cf022ae281f7327af13d58259b092f085]) (by decide+kernel)
def stopd8_48:=stops 40 [0x801c12dc006e96e0037591ee03216e032323dc01de96e007d4b7002625b85d8200738200c8e7040191ee01716e0802e3dc1000ad3dc01a2cc1003479820068f7,0x2dc7e4816e0886a39c67c816e58240b70ed205b8bf902dea10ac7382a840e7055081ee407ccb7271205b900f92dc524816e00584b7001ee5b800eb2dc0566473,0x115902dc9f4816e30240b70410a40f72057e5b9033f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 663 2585 [0x279c185acdfece10b6d733457f74e52adbb4062c0803b64f42da60456c49de6b5d5ce859ca04215c0aa4be9c018b14191a225e9176f3100c59c595515392f283,0x3ac5d74e96f201138218c1f1b62127012303ce015d8089c6149442087e7412d84e07d2d9b4a4bc36d44fc08ec00c78467dd60e8179842f900316a7571003b67b,0x38808b9d2f9cad2e7b3916db022c61137177220810ce104221243e0a38057602272298b3efd85b149e1fdde62076a5a45b36f3e9f6deb6a39522dae115f17750,0xc97d2213621dc0ba9116e22fa4ed110520788bb92dc2728866633db3a704a93d93a84db3a71095d6aef30d8cca9985388360873166ea46d00a3119dd445c81a5,0xccc60683529c41b6b4400e1848c0839069c023300e19d4912dc271002ee1e8036e2de415ec39d0848c189f08b382d2500386021bc6c21ac27620d88c154b605c,0xf7f24b290066c13fb10ccc64f76de87477005dc2199652299a4b190d8aa212d668899006ed503e77536c45ac5b4971220da7b4441c81e2087316e0509cd7258,0x70503302bb17b15411037ee45504410e35052b125e16c382aa7399a03a824382244ba88b504a08cc1154075045b9da81f4fdc8822de02d2411c21dc5076de974,0x18e4bcd7068e0a116e09af50442a8801eff50539a0305501a76203467424bd232a87041e71b598a666bbfd228]) (by decide+kernel)
def stopd8_49:=stops 40 [0xea40b7131205b85d8220738220c8e7044191ee40d1660881a3cc110347ba00440f3043ee40f7049081ee42e16e0885c3dc4102dc402207b820d3207b8221e0f7,0x8a08cbfc998bfcc68bb1198bf8211fe07c7f81d1fcaa47f81b1fd2dc7f8191fe05c7f8151fc3dc816e1d640b7215991ce1ba40b70dd20c8f7c840b7c84191ee3,0x1924da5fa2044da6f93684097e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 727 2614 [0x58be985b8c2316117b08c19000a1807dc2b1ca33117f02126b4a03282213c461c30560b401432ba80c0a086d393f9e9005ddcca4bc665043b8945539c8d1081a,0x8495247a525e959ce7e02240d2023310220560c53c463c179822e90cc10050c8508844f0ccc0d05b8c8c71183c80af909a20608344cd1922786d824182b00bb9,0x5c1682daac40062c03b61034e725e0d1c8d10904384bc400c110c705e8800c5852f04fc705b9c23261b41ad56212f1fc155054bd18e080316068e8d7b4368c15,0x3146119b0a400e1808cd5053b1182a98e5bd412b445b8aa08bd83ce549eb68879c563b9533a821ce2408569021044f383a803b6d71009f92018b027f38b75846,0x4c5fc42c066c105c8033631c131d477004bc2005dc08cc9f240442a880b59a3b445b98e6b92ea0880d39c0ed1003862a80445b98e2005dc3d006dc2057388234,0x60a041ac68218ba94ea631a96f47167f40f098bf885b3760a05330be1335d12c041c2e52b046316ec400e197d10b8bdc070cec423580bcfaec160e20336fa078,0x10884106a2108a68c013b02f068d29d440694d1c1a04415f513b108453560aa88178a46346b107b4d0bdf19ac6a53a98c4068810410508820ac62f504c16204a,0x409e9527a108a7519895d554469be91a58c12]) (by decide+kernel)
def stopd8_50:=stops 40 [0x214204bf081d45fd40812fc5d47f1750812fc2053acbf4e90812fc204654bf8270812fc206094bf08132f2fc324204bf4408204df3430812fc204f17a885d4bf,0x9be19210a5fa20410a6f864ea2bd102d467c158fe8867c9f441da5fa217f2fc326a15e8815433d102a86fc148fe883e4bf442925fa20478dd081ac5f820812fc,0x448011f68ae17e8815c3fd1082fd108047f8649a197e8811a1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 659 1652 [0xac524e108551994c27fc690df4524606049291b234cc427f6fa23406069ceb5a2923022840a1e307dc518a7fd78ca47c53291b01a228033610f473e1ae263462,0xdc00db403253293b0a560276400a991a1f93cfe14958a49c9e4680e9edf9d54422dc12350eaa148f81022a9ad18ca4dc52664531003364f3188e039292f0f4a4,0x401c719f018801b708d74ca1383f1eaf701b718cd63d294314d2b1402ce11d4cf85286104ef6c4a5c9ac4013718ca4cc8a69e8c2743fb7293f03d298149d9189,0x5f4ff6e0524608064a56c3d295714a98d653475154667d4ee4fe80d01d4e74268954a710a53c05296466694f539c4528ea71effbb0034c00db855e0a9b2ad7d0,0x48710882973014b7aa235dd852d6134a7040680c21d086fa05ee2c4292305ccc0130d18feedfa8528e014220287e4e52ce29632005dc20066c9e8c46f83f2729,0x21c520c7f7297f330349794a7850e998a1d053060297f3b0a5ec068a1d11a14a780d153aa94cd622bca744bca5cdcef44979ac54fe52ee29d12f296f73c1a53d,0x714a98052c29e0682ffba5c4bf92ffcbfd22660202960173094c78a62c93d3fb22d07ba9a03aa0f73340690d01a53406851806d887131f9ca60ccc497a46530e,0x833d54c746fd48b298b080f1805cc1e20a56c9e0b10866087e805cc0d0b7ee53d3b1980a586a7d198a5ca0402862e25e8bf014b0b8138fea1b83dd7a80286295,0x42307a97b]) (by decide+kernel)
def stopd8_51:=stops 40 [0x49e297e2ca3f8b286497e88f14bf442ca5fa20f72fd107597e8811a36d102346fa24008db44087dcdf440921be8815c37d108046fa2041a66fa2345da20468fb,0x89ecf1bf06278bf0b927b2ec29c9ecbb103ac5f821032fc40e0bcbf1f11fc40c7c4bf0420678df1f13c5f85c88197614e2065da24e72fd127297e19305a5f86,0x14ec8bb0bb0a72ec105397614e7991b60829cf1b614e3065d9f0853976]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 731 2659 [0x2965f8138095aa7bbdb7697dbd10143278b7f847edcc47dc02d202b303034454ff26798058e04a4bc6637d54018b65b501c388009f829c5d4f74623e619cb3fa,0xa1703090180b45a5ab6a012b2a8b9bd31e9c018b7b834013d8a23a8f67e943f27292fe6028616805cc03c606213c47fc0baa1988014321fa103316ff542eb7a0,0xd00bb9090d443f2709ba9e0ba88c04fd515c0d069c580c584f42e0e0481dcced40796a8aa4be9c1a03497d4414e20d020f65e0316e750086c0680256678b97a7,0x33400db2bc29d44207413c45515466001b6aa1090cc0052caa037a6b8028642ea275267449e01b6120b0db41e06849d048066d513fe801c7541318db01533b82,0x212f000db083102af298f6a86620050cad20052c7d57d41170f210f56b08f75300db00a584209c0f426881a0036c84050c362cabf8d90170f14c483cac660a1,0x8186ec420b46a331086f90c4d115084d02d1b508467e1a0280c1680a231a33e06879d48066d513fe801c7541318027621a0177212140804ec21f753c0d0508a6,0x26e766367408463a01373b3183691a14110e96331c167d041114d33caa8617c4d21d002be4506a738a0057c9e8801c70cf39c7a00af94310a5b958231d3118d0,0x103f82225d4bd02e3e121f5428b142098816b1c402c502e2e121b434206a4bdbe816ec2a258240805d98f0d0163810cc6f81a233406ec55004ec2040d4c73740,0xa8816054ec43d]) (by decide+kernel)
def stopd8_52:=stops 40 [0xe5623f9588c197e0860cf19e0860cf1be78f1cbf2b13c5f9f0823c67c199e2fd3b4f17e172c8bb041725d85c9e646d820b93c6d8c185c976082e4f1be14f58bb,0x1ef06f9159e2fc9f4f17e30278bf047b519e33e789f2c13c4f8769e2fc5fcf17f06e3f82a878cf0550f1be783e4bf1493c5fc1a8fe30758af04306578c19e397,0x80478df0479919e08f3237cf1a2ecf5c2fc41e2fc1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 648 2676 [0xadc2801d724225c489d50a2d4fc068060bc1690056e6f8bea63a176f102e461223434015b9be0f1ea4b8df25e2c175019554e77600919081100ea225e9081622,0xb406885095e33a88b510ceec485bb21c46340b0421543b5ad1058821a270e0a0b61a1be08cd0189a2a802761144d102867762a99f13b25c372a3345702f98c40,0x81a2875535cc68170c55101a43a067a8af76098c5505a760b10af1233487400e192158a8716638843d29891887a079d00e1857aa94d582a884530426886f85a0,0xa2180441861c02de74cc410fe0450e81620988d745134463187d7040b5ce084d061f5c102d738235ea2a98caaa0950af44bc2d021eca1d27673762870e72d440,0x46b88258c0143091587b53e82d2b5f9169b976a0050d0f9c40246044bc55108344bc5535c0554408e4bc57a0344088146bbb154262103040684c40adc19d12f2,0x8bc89f93473a15e517a9bf50448cd0c110bf0050c2dd88275059543882620442055e080e1c222cc682ea4be7a829580f19338205c3043f013182c40b31d03f27,0xcc4]) (by decide+kernel)
def stopd8_53:=stops 40 [0x3f887c1e97e21ea765fc1d8ff0723f87b9e2fc3acf17e1ba7991bf90f3237c374f17f90f17e3ea78bf1313c5f823c68db0478d1be8011e36db023c6e823d70df,0xf84b1fc2d7217f0923f90e8fe08874bf0416a68fb1016a5f880416a7fa528fe9de3fc238ff08a3f8ebd62bc10eb95f0863fa518ff0823f887b22fc108797f07e,0x80d52fc4020d53fe1347]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 686 1165 [0xbd03e7428067e032f1172f144a7fc2e7ecf14d520f44010d8978b42131044053ee29eb02d0540605cac5050091b9c36f80dd851003c6046663c353f4331bea1a,0x627621014ed8a73c213104346680c4d15426213440a19dd8aa13173a050080c581733232f319c453f9aa502108e00c58582ece752fb78316ec152fa89d880505,0xc1c16210842177db89a4342038e10ccc62815db4ceec42c102168143f433318844ef6d037621608121c413029fb54408275118229fb09a081a43881433bb1542,0x1af4e5e4340b9d80a87d4c504e0b318894d0a86c0542ea881138fe6c3254260060c24960625dcea13a16812a0f15058a62760b1090d0a81c0815b8adea201114,0x446bd3978af40ba180a8bd4c50bbedd6b0442018314ca8ac21b735820aa5302a2725f442a23534216aa22989e82a83f820a72f15e3529d4114094c42160fe21,0x8065e138aa00ed8a82dcea53cb82801db08a623f3115198a84c27c2de2138e858014b02ca83c547e0a8ec9f070060c24a609ca82c30c42a3714ca8cc73d7507f,0x80d0dc1e988a7515445302a1702a82542e11952584fa2a1b08408050ff2f27f05d3c24ae07107a213a001db4bc0a83c548e2a437301830d401db03f8ba59151b,0x4e3a264ade24b64340602240069]) (by decide+kernel)
def stopd8_54:=stops 40 [0x2a867c2a8ff5027cbf1f3644f821f327e14c7f271044fc288fe0899cbf041f25787cca2fdf07c97e77e3f8a4b22fc10a497e29328bf7c2925fc278ff90354bf,0xcbf09317f2ee1747f85b1fd567c176aafe0bb8591fea642fd002a875854822bdb02a87782a970ef100aa1dedaa17e22a17e0aa4a33e15c7fa81f65f8e3d42bdf,0x3c11fc5fe517ef85f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 529 2435 [0xf1054ae02a5319a15278cd39c4fa081e08cd0a30c5870463175119a2159bd4425620844a64686e53824bfa000cf02ec42fe2f7470450a37a80e539ae26753411,0x5444394c1e5c1a82210a60897d447104c361fa8a96c54a615a454ce129e714b788654c628c7130ba1c00cac028e09704a97c77c2a5b54186840bb123890fc3ef,0x988c0206453561b81a21084268afa94dd892b01fca96c4ba3aa7a8ae26690e281084ae03f952bb9d3b81a24ac07f2a5373aa90e21121a03f3a034f7a6a5d085,0xb53074028e97bd10092f040d0a7ac04c5639a4054c6e7178aa257ab25c97bb12b14a5eec2a6f015358026f094bb842f564c4e04772bca69f15447380bd04bccd,0x5a103bfdbbb108d6080d0590c96aa1bc182cdc1549712103bfdba1a2a77673d44a5c10fe0829a408a055e91539a5e2b10a99d4c125c1fea00a3865eaf47d02a6,0x123fdd85196263343fd03c10ffa88c62d0d10a35c7a019e116c1fc31034454f6767b88e3ae54ee070]) (by decide+kernel)
def stopd8_55:=stops 40 [0xc14ad46787dea2fe18c7f1c7d457be05a8cf09fd45fc308fe153a8ab09305a8eb19f944fbe19f27c24c67cbb85f1fcb06513e7863f820ed2bc3b6517ef83b4bf,0x12fce6c7b0457e57822692fc10fc97f0de3f8498fc9779041cbf1020e5fc368ff0d63fc348ff0ce3fa005a8eb042cfa8ef6c0b51de0926a3bc402d477c32822b,0x85c85f880852fc21427cbf08526]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 526 2719 [0x5fbc3148d610eec7704469c5d45a46a13fa2170e709a3e9dab68ad0028e28a1d8ae9cf8ba8b4c3885102525c2a0154e8408247121f87db122854082bb3dc471,0x39a0fed8843abbdb6c441fd5bca2e8e18feef6db17643a3936cffd8843bda24742028e37a049a27dc1d3b2580a3a2d97044350f50510eee0a3a087475aeec871,0x40bce6cd1507db792e4bc4d0bcc4568ee2809bc144a43a3d17f475199135a10c09bcb680d40147276431541fc41aa8690efaf153bdb6d09a2470a0025611211d,0xd0dca6293d115f52989a1b8aa8206eaa2a9bf834840eff6e0923838222584b8fe094bd540b40ad860e0822982f680a38408242a1c25f0d09f42ec5ee82372211,0x56bf070c498c6e468af539d54480033d50412056b19db4b892f8df2c8d3dd3b05d448112f1344805a352035504972999a1ba97a62086a00958167a881688d054,0x76538848c118e81f93a107b53e8a]) (by decide+kernel)
def stopd8_56:=stops 40 [0x2fc606517e30216e5fc3c8ff0ee3025f854a9695e152a0a57aae85495e1530ea57aae8fe15358af55b1fc24c11a3ec24c417e1262011fe08854bf8731fe1c47f,0xff1063fc408ff0fe3ee40c12fc406097e68358af0468257c3e8fe089dcbf87b1fd002f07d88f05f8805e0ff55b045f930f82fc9dfc176089acbf27d945f82181,0x11123fc438fe9763fc428]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 577 2733 [0xea803ae453a8210e56a4fcb886d108e7e66e069f4bba00a581c135ca56881624d615f6980b98dc97219515ab9bb0507f95eaf6800970a54c41b884a608221102,0x980e0b38851ba55103f17f42a94c1c014712cfa2159f002e6070051c4b0052c298e070051c4b29821b7e0dbb021bca0e00a3aa4b2881358888a622d751038028,0xdd85a8230e8971083887dc25e1d2134100adc6b09a41220dd893b04bfea215440fc50ade096f3f8825347d102e68501831ba0578341fa4341197a71eff82be8a,0x22764b8cf0123252e02ce10db510aa080c18dc052c04e3f463941624de057d43d4ad7e0c4569b826e2026f14059c80052c00c18550427106de8014702c97a895,0x5de1ce1376211ac10240f6a0a01eb0b3fe8ef045fea2098ba82804dea63760d1a7b98e21ec3127306e210e70167de740af1406821b8bb108094c0d21ca6080c4,0x877d4d61315513bbbd9e97d1177045fea2098b0344804cc2ef5044b5c512c4408bdbe450e4ea00998440840a023325f]) (by decide+kernel)
def stopd8_57:=stops 40 [0xbe1008ff0e7644f820e727c107397e13f58bf0413e5f8f58fe3d613e5f84fa7a97e9e613e5f84f90f97f11e13e5f84fc4697f902dcbf0b7345d880b72fe22c7f,0x1225f9838fe1f660e5fa4e8fef83dcbf7c1d65fbe0468db7c8011b6f812437df02b86fbe1008df7c0834cdf7c68bb7c08d1f6f90023edf5c2fdf02b87fbe105f,0x20f527c107a97f1263e87dd62fc107d97e1f7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 853 2744 [0x8857c2d27e8e009385d5c2516298510027612bf6f100f398f5e351084d10afbff3a04086ffce23a534155143a53402875fe8a68521ee3497eaf834a620aa080a,0x3faf2be33f0073d5f7fc677c29965744e33f01cf57c079cc7af358039e0b411a633f10080918cfebc4481c0b50534d3fa9bf891c0127229cfc4127e247017303,0x7ad3f12d84e07ca6fe2df31f1a0feb175b09478a07fb04a75154773edbc39c268b4d081da8f7fd00e7abe8e2af298a6781c0048c67f9fd1ffa6039eafd41473,0x7ced0ac05cc2f0fdcfd095185803760413d7ac728df03e252e3dcfd1ea37f5eecd7c3a35a09a03e08d78949bdcfc135880d1546613552a81ada891fda0084c20,0xdea5b05cf8c5582ca0e25569f882d80a585c77116d2b1052175f080a5817e03eea86e0e18feed6afde863c701f75db96affecfdd82e2c5f7c2ebe12a7094d84a,0x15982cfc69dcac55103f88e37c6a2ab45ffdd1ea08802872050e2a9ee2b895982d1b6de8113f0074bdc1084fd231c5d8c255e16568826b53d403c6bb67e0b1,0xbb584afc168daac17a0454004f65505cb62445707fb7ae726ac12171ada82576403c60b6256b9c98885b35d45f803ee47b889d2ab076b44c7262fc4adcac4429,0xb835f0c447d358abd5312c7238d447bb41201eb3b1ff1dc4731882102133b0054d511ccb6d82c402871ee096195a383fab82041c55c46b444d05e87f021b00e0,0xad0aa1238501f8880f814009702cfa0822298012e86284d0025c538625a6268012e40396afa38b820072caa2004ac238861894c536c8048c5fa95f1115f1004,0x4c0a081f12d72f62c0b1c8e9d887e238cf0411022050cc10280f824625a6f62c7e24c14026f531bb]) (by decide+kernel)
def stopd8_58:=stops 40 [0xf9253237c376517f92517e3eb28bf131945f829468db400a51b60a55c37c402946f8294c8cf052991bf28d1772ae17e22517e57b58af0457a57c4a8fe1eac89f,0x97f384023fc40b397ed8417ed84023fc5f434cbf0d3345da00d32edb06997e2034cbe047925b822592ec144b9760876cbd043b65f87bca2fc3ae517e1bb2991b,0x804023ed0082fd008047f881f72fc1182]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 812 2767 [0x100f1810b394170ea08258c40fc502c2786003ee5f839ee918f8d00fb844b6c0bd4fb517e8dea1618004bb5e23510202c560804b903f12868a68e200dd81fa3a,0x2e702e00f18a084eac772d83891386ad896f801f70bf10229d432b5708389e4d5825c687512fca243fa82cad4c84a7a88420025c2562848076d0e8e2fe76dfe8,0x3f1406890d10842a83f8688d1541f88212762a8855103f14ec12ef2403b65525d2382d5d0cf049188285dcc25d60ad5c2d0fe043649e2f00707f0086c5168421,0x7c4d0ad7c56b617bb11340ccd047703e206f89a13b27a4930618ee8c62047121f878b10812762388160fe188083f29dd81680a234560a282040bb04a7a885510,0x7d03e26856ee29cadcc0aa37c118e9856de0fa034115410e0e8ba856d6a64e49e728e7d0512f9713ed311fc9797a762a8df402e022be95b38372b630a9dbea3,0xfe081b8616570e0de0e15b9849656c614078111901df309c88b005ddcc4095b5801030ccc61f6982d581a1b8a7fed307a8c32b8304dc8b9e130a4a1656fe2b7b,0x572e0050df79a178f0991a989838050c120efa028609b348ae4c571e8676cf3534022302c02132b1dea20064c00678c63542e9803b60addd7f9ae56ce672b8b2,0xcc4c9c305e2b83229ab473bd0050d0ca60ab0ae9c6e15d19002864f82638b0050d510bc781e932b9f5305f8b8630103543707bce2d18d3e533b2611911657364,0xca5d3ea9d070595e38453132b0afb4d237046195e1a980b3914d207aacaefc0e194d3eec2bbb08014303540d4105e9f11a60bfe268aedc57662baf15d5a19d73,0x14bbd8600eb8a60577e2bc3151dce885e3d2b8f2b3aa45802ce4f853420dea7d74e98e579e3ce82c0af2]) (by decide+kernel)
def stopd8_59:=stops 40 [0x417e20e74bf1060a5fce105f85d880477881c08ef10c8bf100991de209d4bf17d105f88043867f8e988047f883352fc41a2ec402347d88345f880468ff4020bb,0xb8c8ef275b85f8bedc2fcd5c2ec11ab87da0b85da00570fb167b85fb6b85fb60570ff4970be049c25f88045f881a12fc424f97e74220bf1073e5f881c32fc74c,0x1b242fc1068976084bcbb0424a5f82]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 1066 1218 [0x81a15558af7c2f2642044b4af6d4d15ab8595958ac6c0e21003265622129ff0b299f14c5924f802062bab051d61e93d788c4c8862caf5c57a6017930265ea651,0xf40809bc57dea65786e67b95f5842ff1fc4ab0d544bcaf9c2b2a3302c4ccc211fa87a95afc188af8c6f2e0822995e184004de39956d9eaa98f0c5a972bcb12ec,0xf07f48a63c15dd89f64aebc14778064f6e23172218b017970266ea654432ac3127ca25e57ce1595fd8195fb8afcc6f0c9729884534609f64065726564f668609,0x800cf634bf1658061099d95cb88a7c09bc579601672a68e72ff45639b89f2be7201677340a1ec32986eac4afbcaa7bc3103417972106e25a57fea60958f8422f,0x90c4582e4f8ad12f8f0c052c3326ac9f1d0ca623be2009bc58264f90ca68bfd239e34bf865305d58581e370b02d50b01c9f045a108109ea2007dc0a2ff019302,0x7c8772715792e9024ca3cc4fa62c1b4311f55a3dc4026f15ff8afac57b62bcf4329a718e4c024315cf9593e7a1bb2988a6ad12e30c052c3d26ac9f2caa534a6,0x76a62f3607a3a76260bf170c602062c371619aa16178b0ad51e83868c69f27d7118f8050c3da61b9315cd8b09c572e182f68322fae179b09a59ad131b016118b,0x12c638ea381cab7c162393e00c18af1c73135720f7104b11c211eab070c4d4c9f404d5a01bd4b180286134f43055a37400a193e00a5903b0c9f4b10d50b0fc58,0xee0517f80c98140067b18bf1edb160184d8cad063a2c530f44d7d0cd75627b8ea5905fe0e15638b14c9f1ed7002ce135b087a589e3ea56bf0657c6374246ff4b,0xfc1b95f787a00a1a1d4a62048f7487a4d593f38a6262254d21960b93e13c301f700800c980033d8d2fc4d9d0c0f568dea162d93e8052c9082e7d2c5704f51003,0xcc0b0b17dcd084117d0ccc60c1613fbb988330050c4d54b7820e9230a3dc2e4fe6232f2a856fea7511340ea09f4a606824bc974df027eb130fa5312b40894cae,0x18a1595919210167b9b83f97fb38ac065349e86f0c972995df958306a0b108906eec43d168a62841400eb8457de562902818286ad002864fa001e307813fd88c,0x98f442a820ba94c280f0a310c05839930402e64500e862b1131f9c9a0ddd94c403c62a810ce58ce860e019ec600fb93e266895a01e31631a7e827421dc10067b,0x168328ca065ea58cb1bc008183980286a64bd447b72053567616379147d8a04c8e0b434c0604c0ac192f9716f6983f892f2f21a05e7c0301ea6280b1ac0bea21,0x8d02fffa0a06c4686]) (by decide+kernel)
def stopd8_60:=stops 40 [0x2ce68bb167345fa01672ec127d97608e94bb045525f8748fed8d176d811a3edb1a2fd0362ed036047db61f72fc107497e2fa90bf4868bb4868bf4090bb4090bf,0x8011761768011d6802a411d6819176801323ad013a9762fa80bb17d4008fb40086f4fb40093f4fb4068bb4008d1f6086f4bf403ee5d82345d824e32fc11d697e,0x44c668fb335345d822af2fc113197e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 938 2732 [0xe4ec00d3032b87163ba991a2a92f13400d303416d30acbc20e941751b5d452cbb720b40bd192b12b8b1639810064c20040c57dea68a65bca9e9b806994b81a53,0xf163d858e9452ec4a32c5f0f4ae6c572e04129d455199f53bae7509a9a7feac5c0d298200c9ade8033d8d58b48cd8e82524bb524305e9c95883f97f88b1ac577,0xe05fcd2112fa90fcc9e9420208e89798c181a093f22f0b1ec225e020642100a4031610d4160897850480a3115c7b98bd0208018b5428645e0d18b7c0103632c7,0xa16532725d69018b09e82c7f730246c0bd584dac8025c20c244c3ce20497a3803162c8303400c58051c9fd388012e178b29803162765d791048b9180cae4c121,0x1410cb22c032c870296310143087d298f401432b52ef401434304fd30be8ea004b841802ee262449fc998c1ea29f301772103c62c1461ce00c5844217a1ff9a3,0x4a60fe08031604b22c2c48e0e5e068897d442f1062f0135c0040c0590ea6268ae5302f98c4062c912f10b52f4c0ae9c0ac18b7b4c1fc4979790d02f6602ba353,0x4bc580e350b23d4ea530076c8018b02d4bd302bbf02b0612f97760822682897885bb0979260e188404a63da9f4158591e01c3299b91a20062c24305edd4d580c,0x6df8e164b83704dcc842683f92f02c9b4b822992e6380698048c93e23d2bc32065e5303497e75101074b25c90578e016727a2953106e08392f42010b24c22044,0x44594640e3fa107fa801a601d2a7a82c103f82b550b27c164b9082bd721ed401670200eb897298a0dc43d457a60025d0c4014754a60132e4f8a31e5c0051c4bc,0x83fd41129782c500eb80afbd4c5165d8164ba2cb70431008080a3807f7608a115e2164fa5e165980af7d4c501a5302caf213444ba65956420076c5302ca7203,0x342bf30aa00a38b26dccdc512f40b10a1fe5e032cbf01649a9cb81a0bd0a25cc7034400c5824e4983765bc10028e0b26c0d44533e88103444b815f1b99ba0974,0x8034c0865ea53112f3]) (by decide+kernel)
def stopd8_61:=stops 40 [0x90bf04a065d823a72ec11e597e08c64bf051325f822652fc11d797e17608d1d669917608d323ac9d4d1762fa68bb17d0468fb04a0268fb0455e68fb049fe68fb,0x242ff245097f13f90bfc8a225fe450f2fd437217f9142cbfc913a5fc4de42fcf8f217eac390bf55fc85f8eee42fc5146f0428a57821312bc106e95e08774bf05,0xa0ec8bb8a5645dc51b22ecf8c374bf1dd0dd2ff2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 811 627 [0xefecc812ec42a887f644712b29c1b7d4a797298843fb223f317f2bfb166184f836fa90e069ce4232225e268590641435a9c182fe620195fba188972981415803,0x54773edbc39c2681fc0b2fc3d04a61bd4fa81c865302cdb02c42cd743870197764bc380cb34deeaa0c38894bd32ccf7ba0874717f2ccb46123fbb21cb31c2fea,0x537c90271ab0f887d4fd3177da503de7270c13f4c501a20be238cf104d01f075e6b041355198ad545607cb31c5946b7a6f9204e303e58c62c03082e6b4535751,0xc87d9e90b52f4c0b03c2560342ded307f125e5e4340be380b02d4c5542f88e33c44408110286690b2653407f5e58ce2c077301263ed207c50cb32c22ca75383e,0x453f6d608a41c5136678160982753be445223871090d25e4b9ac104c1862b02cd31ee595e1ea34533eab4a5c4224160b93e89a0103e092e4bc1546f8231d34fe,0xbb01a2098521e28a333c0b07c2d4fc9fe98fce13298aa0a774092e8d090c5522990b35c165b81a84ca42c513ea8583604b08c4b9f4ad4c3522990b33c16558a7,0xeb9d0240728c269d89d8812301fa0483dc424609d884cd3dc420b3ac59ce04210811d4268a44c514e35a4eebe87384cd609dc39c268b38c59be0771166d8972c,0x582e4fa4f3c89a33c0f4f8903cf209197d542cfb3b14350eaa167d817633d73a7dd885059ee11d4f71542cf73b10221c4f8880e5d895e22f180e42cf31677805,0x3b25c372ce72a8888a54383ee81233442a822100fca7155100ea2403521d0804263f4a6468908ac2d037b859fe118]) (by decide+kernel)
def stopd8_62:=stops 3 [0x11523ec538fea12c8bb]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 26 2874 [0x1550dcc75114c46355112f02a]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0++(stopd8_1++stopd8_2))++((stopd8_3++stopd8_4)++(stopd8_5++stopd8_6)))++(((stopd8_7++stopd8_8)++(stopd8_9++stopd8_10))++((stopd8_11++stopd8_12)++(stopd8_13++stopd8_14))))++((((stopd8_15++stopd8_16)++(stopd8_17++stopd8_18))++((stopd8_19++stopd8_20)++(stopd8_21++stopd8_22)))++(((stopd8_23++stopd8_24)++(stopd8_25++stopd8_26))++((stopd8_27++stopd8_28)++(stopd8_29++stopd8_30)))))++(((((stopd8_31++stopd8_32)++(stopd8_33++stopd8_34))++((stopd8_35++stopd8_36)++(stopd8_37++stopd8_38)))++(((stopd8_39++stopd8_40)++(stopd8_41++stopd8_42))++((stopd8_43++stopd8_44)++(stopd8_45++stopd8_46))))++((((stopd8_47++stopd8_48)++(stopd8_49++stopd8_50))++((stopd8_51++stopd8_52)++(stopd8_53++stopd8_54)))++(((stopd8_55++stopd8_56)++(stopd8_57++stopd8_58))++((stopd8_59++stopd8_60)++(stopd8_61++stopd8_62))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA (LA stopl8_3 stopl8_4) (LA stopl8_5 stopl8_6))) (LA (LA (LA stopl8_7 stopl8_8) (LA stopl8_9 stopl8_10)) (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 stopl8_14)))) (LA (LA (LA (LA stopl8_15 stopl8_16) (LA stopl8_17 stopl8_18)) (LA (LA stopl8_19 stopl8_20) (LA stopl8_21 stopl8_22))) (LA (LA (LA stopl8_23 stopl8_24) (LA stopl8_25 stopl8_26)) (LA (LA stopl8_27 stopl8_28) (LA stopl8_29 stopl8_30))))) (LA (LA (LA (LA (LA stopl8_31 stopl8_32) (LA stopl8_33 stopl8_34)) (LA (LA stopl8_35 stopl8_36) (LA stopl8_37 stopl8_38))) (LA (LA (LA stopl8_39 stopl8_40) (LA stopl8_41 stopl8_42)) (LA (LA stopl8_43 stopl8_44) (LA stopl8_45 stopl8_46)))) (LA (LA (LA (LA stopl8_47 stopl8_48) (LA stopl8_49 stopl8_50)) (LA (LA stopl8_51 stopl8_52) (LA stopl8_53 stopl8_54))) (LA (LA (LA stopl8_55 stopl8_56) (LA stopl8_57 stopl8_58)) (LA (LA stopl8_59 stopl8_60) (LA stopl8_61 stopl8_62))))))
def stop_x_8:=toC256 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:2483=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 302 302 2483 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=2483) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x1b25fa61ec6262ec2847b181425d8c0a12fc61e2f48dc617a00616a00617a30517e32917e48617e31617e30b17e30c17ed0617e30217e32c17e33817e302ccbd,0x3f63fc5585997e32b17e31917e17630bf0430bf19e0bf085185f8cd45fd4185f8998fe42e3f8c2172fc96c7f1ed1fc60f697e79a3f8c14b2fc3647f18]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1228 305 [0x79497298c97efda0cf9ec0f2bfefdfb09877c82330e693188bc44194e701c422441efd91a6b92cc622914e703c40e4966b97dfb1078c82f2582804ddd853192c,0x90be13292c3e65d88113917f67d28ee22b25f7ec26510a911891083de5d85408f6079af292e5f7ec2621f263292c3e240d0994435e2e84367d98ea22582505cd,0x7cfdf626dd284cbe3d675535a4b2518ca04c0d3dd42d4424524c1117910793194fbecc620f26b29f4becc75103928904885e27621131059ac0f11b92fbf6211b,0xc0d0de5da4cfbaa1d60ebb7623a7d31a6b325d9cecb45a8ae480c5e28a84d64ca2ca7d28aa8ef27bf88f76e1539928941f697ca43512bac1d45f26f9d50dda89,0x3bb3ddb4ee374d0eed76581458ca217c90a2c686617dfbf617dfb5efd85042a4f67b26e9b751ba9dd60eb8761bb31df78fdcd7693b2ca4fd9f44d0502f2cb298,0xa8b51639723e227208c9d78ec4763bb41d97d8e98d6099689c8a2fb25ca85e24b04e3a85ee9310231a1f29d828110bc44ba875dc7ecf698092894d62a749be76,0x9a74a2f1d9eedb777ba96d9c6210b248150d14dbf6942696b9042a8a1d4231fbf6095d06eec27653b35dacedf7753bc9d37cb145f7ec142ea66e9310c622b32c,0xc42dd20a9aa80c4596504774983d29ac5be48f92f18866543444dd25ea337514266316d9761404a8318842aa33bd131af61afdd30de547bcb8d6e9154966ba3e,0x7aea4b23e3ae18e20860275e7778bbedd21250bdf1a01751a2940c04a85f545a2d18c5e64140cb1d716e98ce8bb4e934bcce31085ba54d0a3a6dda88d751a3b8,0xe7487908f962e4949173929f48f92c596718d46024074e2b148a92e8887e4ef4a7d0de7bcd725899d35a10b0c99a1674ebb51b3b512f92022e322c32633be7df,0x35c1dba2f67288bc441a5a7382e33d24b35d63aedd9ae94178c84816a630288bc448d35cad39c0719b90440504d752e8e1d94ecb318276088a2541317a9de8ef,0x4c5540f9377108dd48ecbc54ecbab75eb17593a7d3195d3b45d64e521aae9fdd24a7f3a5f68be4d546425d824b35c1e3b5018bc0b504d72598d9ea0325880a63,0x3a239cfa33f22f2d41358c4498c29ec981a0835114128749713192c203a4c06a37c8d1b9932dfb45ed4b280c5eaa6b262c15df2cefd0cba90bb515ec71944d3b,0x90e049b88a6bfa1bcf79ae4b86ee34341798c112c0982cd60a1741735eb1d25ddbb11dbae8d0485f02d4c68688a6b1d68ebb7422]) (by decide+kernel)
def stopd9_1:=stops 40 [0x5d8ce8fe4de3f95a8fe4ba3f859b22fc105997e167e0bf0850b32fea05997e282ccbf241665fd80b32fcacc7f2b30b32fe2c47f5631fd58c2ccbf8af1fe2b47f,0x4bd17fe9617fe8b17fe8c17ed3d17fe8217fc1917e0b817fc2517efb817fc02dcbfe078bf45c0bfe198bfe040b701c0b701c0bfe028bf25c0bf097e05ffae0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 1015 486 [0x5fd0de7bcd725c47718094c7ac7727fa3f97acd7c7fb4ec0cb3f21ac10fd2f711819034433f202f0487064dc433f2247c978c10c750dc1cd65318ee4b35c6124,0xdc69a46224a052344349202f034281a6b88ad39c1c9602c47165144214fa8ad168c633722276fae2da191266e442db8a35932da5a09334fa2f35932da71d4423,0x7c9725e35b286826b92dd86e219c40527ae844686e2f35c0a0b388b50440969ce0e2259ae050fa0e4483b4d29025696ff4261e3d5fda69260b359bf8ef1ac92,0x4c4085d7bf68e075c9f4d65047797318ccfa4ca869ae85826a14145266325c9a08bc10a08d6527506a37c8d1d1947d7b45ed4b286e2f6be41982cd66db4fd8ee,0xbae50b5050b12dfe9d47f5cd690a7d57688a05e35bfc7cd705038ea3f45c0917afdc3be1ecfa631dcbac9fe8fe3f8c45d6ecf64c0ed98fb7521ac10fd28f9442,0xd717d05ea3df70e0adc887b9bf8271c82cd626fe3bdd592dcebbf514e1e810df987ef9fd814cd0a10f0690e837bbb206f767da165d440bf62b7f8f885e72885f,0x9de88b3a75d44e8cf5c259bc2d3abcb41bd85918b79cf6ed495e8273c9374d3a7dd1994c6085dd7962b81a235ea08bd9f47b50de4b39661d5caeac8837889663,0x63b8852188f1934ea3753ba33118c963d5b61c1259e123d118f9ca0eb8fb040d116a3d44b45a88d72ce9ad1ba33a7962117741788e72a39ae4b118c66082a8b7,0xaf3cf5bf6a382ff20be8b35d477a466ed3f63b81f9719b275d8aa0879da7143a4e23186f470288c657a250aa2f753ea0de25a9acfa69df746b11d0287762388c,0x12592eec2a2345fd14c707291f2598e507a86e4b111f3e96a1b92c8f9511a2fe2531c37941c97a8896533450e23597dc8d15dd94e2e896597118b79eedf7eb40,0x14fbec975111f359412888f94b711ee84468bf898e5b83948f92c6a23e96a1b898e507]) (by decide+kernel)
def stopd9_2:=stops 40 [0x5c7f25f1fc6a5917e086a4bf143525f921a92fec0d49771663fa8e8fea363ffaac5ffa645f85dfa2fc17a2fd4647f3311fc7547ff5e0bbf550bbf428bff548bf,0x580b72fc24ec1776041cbbb078bf4560bfb198bfb040b70160b70160bf1560bfb148bf2560bf5960bf2d60bf0960bfb026e5f84bd82fc9cc7f3331fc5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 996 581 [0x39b88cb10a1bc23e97b5ecde7d18f85484047ecba884b48ba0e6b81a63be1217585160947ddb863a20a911efbfbb6bd33bfa2903c91f2dba23441bca25a88965,0x20a3ad137112821bc96223fad2108950bea3b44de2dab6cb36d166dd13746f11088f82ce8a08a22542d68b4cdea59569874dba85d071088fd41453794979736e,0xa25e0e5a82091f25d445324e88973e92f2d446b2591f02aa8847d11412591f41f71cd60b3be45a7b22da63fcdbd6fda47cb2f8c671d2ba2a7523bcfd83a97978,0xf6f75d2814cd2c3a080de0825d42b4b8ec7c0508853ea3b44de4b42c48de2a249168d624b3e9759be58c4721ac48de21658511aca1bd4b0c71a88fb76d43724e,0xbac1454081cf7ed1cd6510ee6343ec2883a972e0f44a869ae0505149a25e353446b2a76638a23e59780fe0b35bda77c48b69fb1fe5e028404077fb7c7059ad6f,0x94f50deec1034135c0d043798e5591100b1078f8768351e961cb4fae545565a2281c62ee2e3e505038d6b94597dc1c4225d41298f58ee81e3eb18887bec659f4,0xd2749707d820524c9a9f497511af569acb3a0c3891ba3dc4499226b92d545fc63baa5c04f728382a88b3a0d412588972a970129ee1bca27da9ae55525c67ba66,0xe48837889663d7110543ee5b94f4f70e069ee00fbf87d12be56297beeed294e0e4b2a56a4bef9fed16147759b74fa6fe3bc103a5b92cb28ca1a20de5a7154d72,0x34473951c463199ae0a282265bce2903a9dd5ae8cc35cde2169d5c35c378e5bce7b98a4af456a93aea47553a33298c17bbaf2c1234405f63da86f59e61d5cb2,0x2a0a6f125d4fa1277dc1c52b748ee63f2c4de04dd44ea0972e2ec288112e92c9d1992c7ab6c3824b5ce47a231f3941d75ec0d116a3d52d16a6b35d73a33a7962,0xa688e2318ee4b8ad72a]) (by decide+kernel)
def stopd9_3:=stops 40 [0xe78fe2f63f84bf82fc25c214bf097d45f84bd42fcf447f097145f84bd22fc904b97e12eb0bf0972c5f84b982fda04b97e12e10bfb0c8bf0560bfb128bf7d60bf,0xe9c1fce042f4e042fc4dd917e084dcbf137f05f84289b97f504dcbf1426e5f921372fe2e47f8b71fe2d47f27f1fc25eb17e12ec8bf0bb0972fc104b97ea4a3f9,0x10484bd383]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 1252 692 [0x55d47a879df70462eb076649f60e1f53d166b7ae9df213b4fd8ee07c52f11d25f5120187102ae6b86fa1a4fa535c0a639d2501a22fb3ea0de25a9acd7f71238a,0x4710a0682833ef6a57ca138ee4952083894ed226312a828107d421131c69c960f38f4a23597de5d09a2b89a538fe3d6937492cb2e23d6f391744a3a059d64a3a,0xf04268867d49fe4271de4a52ec283a0de02137623e941413dcbda940484e510891e5d80e4f5220a0681e0682509c93e44050de8e04e5a82e63106f3e9413186f,0x71285d61459f4a4d12220f6eef293917fd1296e0bbc06a4cf220f0e4fdfd8b4a1324bbc21c2698d3e928492bcd4a164c6829f7d98c93e4d6504a0926c8877a43,0xd61bcc622a034572d4c66b89b81be9a9120ac690e8b53185512225caaf5153825a826b86f31d4d208d4268a5172aa2389ef496934a8b9143444b034c746c8842,0xa9927de75a2cbba223e93248384398d16a169950b5895549a67de00e76ada2112cd7a8aa2108c652b287de3769474b3a71d1089a6410747c6468aa1bc15cb504,0xb49cfba91d3ce8155d4a0e50388499ae6d9007178ba9b67de27dbac07e731894fa0bde26b92ca6a4c7ac44d922904e85a2d4fa76af780e2112cd7034423194cc,0x382104a740c82fa13a481f2826b2739280902a762101413186f134553e939ac1677c9b4f64db4ea50f21f762f68de51a79787c9740df134263d68cca1243ecff,0x3ef1ab2435897bd2f710e30d651f7d47a89626bd448c7f4a9e54e33ef47a882a2cc9064688960695349ef4526aa39499e313427a82e1968ee068207cb53189a2,0xac7795b4d4b76b49e64a05234451320810829f50da2fde2694e846fe6b81a2118caa650fbd9e90bea35aa227de2a710e33e957be5eb35f1fed3e3d63327f54eb,0x37c4d09aa66533c1059ad136d3f61f25c1fc67168aa219eae235c3788ae219c46b2955513b15c4d70282ce8cd21c420de6b814cd0551728043ebbc19c26cf059,0xf99a7ba828a4c482c69c605fbeea2fe0e1ec287fbf6f7d85b0a42e3f656d215067d7b5494a0b5ff7ec28797d84cace4c65552e688d65553e81f762f68de529d0,0xa3eea2fe0e7b0b49485ba24d72583252add92a2d4480befda28bd82dd3efd9efdab5251312774ab2e71820a8bee419aca59321bcf792c8]) (by decide+kernel)
def stopd9_4:=stops 40 [0xb80085b80085f840f12fdd042fc20a2fc9042fda042bd80fe11817e7a63ff61ffb042fc34c7f2c3f842c57840df2dc24477091085b848842fc20a997e42210bf,0x2562bc2322fc1042bc1042fc24a2fdf042fc205b97e10304bf09e0bf093085f842842fc208397f50217e10354bf0b5085f843c5fa2085f84cc5f84205]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 1862 781 [0xa6b1242e30343c4682833ef6a57c342c094bc8038958722630341ca5de86818f70cff03819f6b2e7ed4d7291a3392c33dc88d17f10cf318e1bc33bc0e4b88965,0x352c1a8e0d43069f834ec21a6e42689069984050697834acbde10b26dcab127181a4efb51083517f1006918347c8346c1ed6d7de868b8344c531219f60cef019,0x2e55f2330362c1b0ea8bf83806c1835fc06bd83c35dc1ae641ade3be06b586a1b86b38358cf506af8356c19fe0de066ba9490b61481aae47bca6240d5301a9e0,0xd0d9706d7836bc06ad87e068991ef50336c21499f441b5617f041d2161b4e0368c1e1b3e0d9b3d0d9706f5ef123f52581b26c60281ecba1abe4d61b1e28f9259,0xff47f2cd70ddb6bc7fb4f8f5824c4375c1ba667d9521ac10fd2f710930373c1b960dc706e1be8228afa42ff81a2fe083a10dbf21ed4a3dff036ec1e1b6e0db33,0x60d03067980cdf5592520e86b7be870192157c37fc1e84ce0d6c786fd837dc8d61b5e111a06f9837bccf3586f5ef135ea4b037ad8c04379c1bc60ddf18f58ee4,0x8ddf4363c90b18719a9894838bc2961c56d755648b18713921b2e45eb0e2301c3e0e1b7d41c2e17f041d28f0e1301c1e10e0b07039ea0daf01abea624345c1a1,0xe03a2c1d0e41d0641cfe039ec9073b839cc1cde0e6b20e67087318397c1cb6110e5701ca610393c21c960e470721838fc221c460683a43c9bb25592eac871d83,0xe7ca50dff03b2c1e1d8e0ec33d0ebf075f83a4c1d760eb70711845292069591ee2556c881916260759843abc1d56a92e075383a8c074f843a6c1d2e03a4c1d1,0x5953481a5e77968c96e5972191e0c7706b7be877792157c3bac1e84ce0e74c7877383b8c075f83b7c1db60373c1daefa1da604515f486a854ba1ff041d087679,0x8cc3c4c815c1c390c6386f102632344225c9601e1ea8ce01e160438fc6386f0711af50412bc931fd0f0720f030bf820e947877f80efb07877b83bccf43afc0b3,0xbe08a9b92bc97603877983b0c1ae619874b9079183c7c7d114dcd7caf25d490391c1c0e0270db306cd8b26435cc83c6c1e2e3e882bf4dc8aa4b15caf26a6320e,0x60def06e9836dc1b3e2b190d7720f5307a783d2c1e8e3df36d7c3d0c2a92cd72bc9a818f6c7f68cc3cfc1e7641e6e0f33079783cacbe881e4ea64682aa2119c2,0xc3d68cd15e487c583e1d4dc87c183dfc07bd83ddc1ee60f6f57c3dac1ece0f6309a0b394dc8878583bdc1d8e0d770cc3a6c07af83d6c21eae2bc974e4392c1c1,0x341af770e5304cb1644098c8d29d46623195e4807cd83e5c1f260f8f540657921df60ecb06bd8661d3e0e4f0707837cc1bae0dbb06d18ac6435ec2a92cd7031f,0xe7c8077f9ff0d7f0cc3a8caa19cf887d783eac1f4e0fa30235c5abe87cf80e5707099ff0da7158c86bf9ed8b21ac64630d1f67ea19154c735caf26a63db4665,0xfbd0c5f45637b73e07f583f9d8f1e8cf9f43f8d5407ef83f6d4c3f5c1fa67a1f9e7fc3f2c1f8e0fc307df908af81f51082468ce67d01f760fbb579221f6e0fb3,0xe550ce7caf25d2915531e3c5958c86c19ed8b21ace4630d2367ea19154c735caf26a63cb466851ef698aa57c0f41ffe0ffb01fee0ff33d672bc90fbb67c73a43,0xb398c8d108970de28420561027081184203e07101b021cb609c405d504fa537222598c404c201e100b08038400c8a864410ce4799f407ddabc912186c18661d4,0x34fd67c881103754d70cbb3394c10e6718e1bc34ec0e2a8832dd0688964bd4a6068ce7d103307318f70de1a6e071085525d4d70cb308178061cbe09ca6e4146b,0xc330c20f4414c7d9703cafb3880413cbfcba14b8220961047020767a2086a88fa1cde0e6b1ac3786a181c8fd496197e103f20570103b03881e57c416639b86f0,0x2be1cf609c1a963c98d31a083b88af94dc8820c60415cf40e770b0376d8e1bc352c896198e44b83889620be0105b0abbfe0e20ae1073981370de06a389c44b35,0x20e6af8f73e2a9b90441bd5f00f033fe1b0e00eab247cfa106b08338fb5f039fc1c2e7fc36ac59321b0e54dcd7c5531c1d5ec790ce32318635b3faf129a0cfbd,0x5f10aa1bc1d5ec790ce72318637b3faf7729d497a8f4427c02136010970849abe208a3e88423c53421160421cffa1083083f841ec20eeafd37284225d03bfeae,0xc780378d4cabe40d4f07c9725e59d219960c870216610af08558429c21468fa6e6bf501ea67d53735f50c362c08757953735f48f9f15509e3c5964c86c595373,0xaab90c7335a77c10a421468f107b083b91f4772be8051f4430c4b885f811b7a4400d1e1f860fbf204042ed4c0f8f3b87bb83cccf4ef8216e421d061606efb586,0x76980d6f5310db086b8434c219e10cb149ccf748693724aae5cd941c3e0e1b540dc706e1835bc6b0de708638373d4c0d6b52721a4e0d0f0068380cf758320675,0x6b0e3b530442ac214e1083083faa08798418c20b61047081f843bc21d610e7087190817840ac8402c200e0fcb07e38110df01f2610f7b079b83c4c1e1e10f070,0x2e21fe3ed310af2108703fe083888807a3c3f3cff81f2e770f7f079d9e9dffa1d160e872d68a5e40d531392e6395c48199e260887f80f2be4bd4110fb021ee04,0x42cc2116406880404c1fa603e6cee1f060f3f0a359]) (by decide+kernel)
def stopd9_5:=stops 40 [0xc2647f2bb1ff90f66163d9848fe107f1ef1fe40fed2517ef9a17ed0304bf093685fb40b52fda1e2fd1342fd4ac7f6840b76800b76800bf68e8bf6828bf24d0bf,0x5a2f4bf2c79a5fc5d8fe08c15f28c17ef8c17e18260bf093305f85a982fcf182fd1182fc8182dc0182dc0182fdd182fc5182fc9182fcb182b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1472 932 [0x3095e444bc8c110354112b08938d62246111f088d8445df41145b4a1ea5289fe83f134137c7fa7b838889912c4a50f52944c410443c22216110702206110314,0x7504d7011630822bed608ad858a31157277fd37f0dc51dbfd3639074608a9be96e08a785c452c228e7a8440d2f488a1844fd05d05889d844ddf5215b11330ba1,0x4460d51ea968d7571dc116308a58442c8d16514117f5b19cbb21388bd845dc22e61008b7aa3b98c661bc10451c220e46b925116b08770479764c7116754d564c,0x611a308233e44b92923d5a51a3cb32ac8275e353829147014022a626250698d9808cd8465c20f7589966b8229e110f234690a819bb888c98463c8462c8461d8c,0xcbf2238e31cc60b662dca75eee32e2386046fc23761d66508d19992dc88dba1808d9846bcb5888d58469ccd214ee8d5a45193b307e243d491ead2b1d1ae8e234,0x3dea824b146b011eb2357911e7211e30392e66921388ef8476c23ae31d4423a610473d8e08e585b332291478d99b4cd47ab1d1ae8e23464434691225590cebde,0x263be51dce6925d73919cbb20241e270482c2d0c336292d412070ee6347012035b14ec11ff1ac47ec23ee1dcc61bc47cc80455dac4a36192a3898e0b52ef4062,0xc211fb08fb848c6244e7704479c08b8f89118121f4b121b04b88ef84472c211ab08d3842cc6242e0465cee231e117b12e22ce6622b601123088fa4ba2c44ac24,0x87f8140f65d0ead31dd3599ac9ef35c966ad241738cef890786a6c53529d08e7902119b08c999e22bed693b8898fce4fef7ea3b98cd7258ccc602286d677c482,0x74a5c424c125f77c496c24ae04125309279980925811247092192123f091d87739a547f5e5d93be2048dc24660de4b06a70f232ea682245e424562624cf189a0,0x2c2166312870250677127f093d897127733049cc8d96459ac49cc3b9cb24bae52339726a77c4630126f27797acd7a94e38c424d6d699889338498c3b2c86b127,0x9cd507e2048edee091980426096784b2d525c12c70961812bf0895d84adc0959a6d3be255e1095584a9c246312a30884a7c2125894d825c4a5c225261094784a,0x59acdfc778247edae4123705b891583aec25ee04bcc25defa25d604516d21aa152e8d4241074225ce44ad2943d42412e307896f84b6cf44b5c25ae0edf096984,0x7a92cc657d9898f9d826361093b8c7471545535c97f44c5c84c4c2fe083d50261e1130b09839e825ae96e44acdf44c0c90ad897f83d099c255912fb237a25ae0,0x67eb6f6599127f093184cec630491dae4b0122f1ab4b31337099984cbc02656760890a5504c1c25b604adc264e1ed47725a91127b04e2646a82086fa82024865,0x784a2cb580fc270493dae4b35696626a64099c130f0971812bf0f6a089418499c0925b5c96ccd5a5dc4d3c09a58134721343541571dc131b098584b7c095d902,0x2c126b236c90412536ba962211ab498c13770b3137309b784dac26ce66290a0f46a12091a247136309b184135f22569491ea1209618564b3af7a26b613570094,0x27360139701a0894b82713935411dc8f92c4e3c27161a89d88e844d8c88609638564b29ecb12cc5bb4ebc3c65c4e1c09c184dfc2ce84d8c24ab226f686f44a4c,0x13136a121e259613bb5443b895584a9c6b125706f472bf6c44edca5d0ce082cc70723f525809d98109d784eac84f44274ea9ac97129f1a848391f2589d184e7c,0x925d71919ca9226b13df024bed6e443fddf04f6c27ae118684b3cee079f44f4c095785824de2710224b60de8e22be63013cf5b77a88279613c709e187713bf20,0x709e384f0c281614070276e13ab0a0184ffc27f613f70213a30271e138b09b584d9c27e613ef026a61134f099b8044c7c84c5c25d612b309f584f9c27c61dce4,0xd4a60e02ec4da6a03141b12d06bd22e468817649b35298a0b8504c331238793711ac503c24b35c31827b613d]) (by decide+kernel)
def stopd9_6:=stops 40 [0xb17e58354bf0b52c5f963c5fa22c5f96cc5f96205b802c5b802c5f960f12fdd162fc5162fc9162fc8847f1a11fcb0d097e7aa3fa41fcb242fcb46097e5a2fcbf,0x167e2ed67e2fc4247b109585d884ac2fc51c7f147585fd21fd6522f8b322fc1162fcb4a2fdf162fcb05b97e58304bf2de0bf0932c5f842962fcb08397f50]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 1523 573 [0x837041d28f143f028761714370a199e806b79cd3e8a178771f49050ad2e0a13804508c0a0f91ae9881ef97a3e92aa2fa668165629823b880d4a63f501b941c97,0xc28ee14730a378458a3584acc1ade042c9c146e1b47824e49fa1c761467242c628c66e6463e8517c28b614b14570a29b5d229e3144f3c122256144b0a2390a21,0xf3d5269f4114ab0ee3e921bd44294e0528c06c7a99acc687744b46b896311980a4f8526caa0882292e420524c291e13e88a458521cdcc8b14832a620a3f8451e,0x61714c70a619e86c7877319ae4b1998c421084531788a5f852eccfd621f8898fce4fe86f38378c3b98cd7258ccc62286d681e99041c463de99052dc2e296614a,0x55853adf41143e9290d50a9743d32083a114e720dd94a1bd320a7185c537c29b67a29ae14d72d606c7851ac028d6103f04f70988fa8534c1b820e90b14cf0299,0xc0e23188d742a1e0dc107484542c0a8384540c29fe7a29ae142f0a7dbea427d2453dc2e840c0dc98f14f30a779e8a6b8d60b1de6fe21fc92fa4b73581b1e160a,0x3e151b1f443792fa48ee49c722986052bc4e0a3b850cd5f0d732fa08a8b8a60fa489bc955258ae3b92334020e638a398570de46824ba8897a80c0544c231c51b,0x52cc2936051ec286e79e435dc2a761f49054dc2a6655259ae3b9233152f02a5615270a91812991a0aa884060fa48226f247725d80e29fe14db0256e661ae642a,0xc0a3f850ecf3c86bd855259ae08cd0ee4b79222ab60555c2aa6154f3e922a96134106379222a2615030a6f812bb330d7702a8e154308a9f87724e2914c70a5d8,0x4cf0f4c82906143f3cf21afe10f7ca62e554c735c772466835eee468aa7d234a75198843b922ac6155f54063b922a0e14e30257e661af67a299614bf0a5b8527,0x62b1e7a2b167a64561c2b06421f491dea21048d018f7ca055fc2afe7724455ec2aee0dd90150b3d3209619986bf93172f7c9f455cc28135a055bc2ad6a62ace1,0x531c171ef3c86c1843df298b95531cd71dc919a147bda62a8fa4bdf2ee8569c2b460567c2b36106855fcee486e48acba1bd42b26a78f1e027d31c71d37be6a8a,0x12e209c522c0323410df50497115bf0add87a08adb84138a43843e92215b308ad7856ac862e44100c8f1ef940abf9dc91218258e661b064c5cbdf23b9270cbd5,0x4d4d08979710ae7815c73d11acfa2b961e99148f0391f25a057015c7038ee3e926382c570de02b860497060d4a60e0a0d25c44b03440d442141b54a60eec44b1,0x5f0d870fa48aa6388e21ef935e281ef97a3e920f510089a2734a60ee2f51bc9100aeb84c70588970715db5444b4020e2bae10a4985707e4b92c7a3b8fa483057,0x87d2514d02be67a650af7857acfa4b79284225d03bd32ae2bce7d247af7c8a6f24115e33e9202a1e7a6412cb01b0e48ef7cafa215df14c4534c3d320a4b8510d,0x2c0e160347b792fa4d407a8f7ca6f25f4950c12cf086c593792fa483a3bdf22eaa1382e3ebe1b1610840a23cde2e8e3df3af7729d497a822bfe10afd815f7534,0xd8f5335885f521603478af7857ac0ee3e92202be8b09897160f0a9c1328456ad1e2b0e158354160b530557cee2aae152b3d10507c06821fe46b00d8f29a53198,0x86b1c493de6b92c756426a71d41760b0f8586ccf10d64b3ed31607215f303d32083888ad7a3c562cf4c82ac61155b0a979ec9a7da8ee3e9221e80c585c0a5180,0x2fe0825b83826b8b21aa2058fc8862418f2c9f458ec4b35c116372162b13318843cb28684c058f2c81e3e320b16330b178058ac17c262c4e16230f2cbb2a2eac,0x582c86034673dc7f241c164302468ce4b166f2166b08164b0b3383792cfa216630bf820e90b165f02cb60f16570b299e8b278592c1bc591c47c590c4b162319a,0x108b4790a42c5a2c0b438116830b3f8167b0b3b8656459cc6b8b13911a33a2]) (by decide+kernel)
def stopd9_7:=stops 40 [0xb041cbfa8b0bf581aa5f85aac2fd61e2fd12c2fd6662fd6102dc02c2dc02c2fd607897ee9617e49617c49613e49617e287f58289f5828bf1171fcf5d617ff87b,0x12cc5f922372fc9102dc9002dc9002fc907897e49d17e48517c48517e4a913eb1917e09617eb2517ef9617eb02dcbf581825facf05f849ac2fc215617e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1564 354 [0x631dc966b98c66268867d445a4271de1c5202ce6070591c021305afc0b5d85adc2d6605abc90b5585a9c0b51902d3e10b4d85a5c0b3b85a4c1752165e35ca47c,0x82de60f16ef0b759e82dce166fe3bc167724320b2582dc58ac6bfa0788b48bfbb05b8c2d6b05b7df45b6c2daea86e0e02da616cf02d961716c70b619e9ac363c,0xfe237221ac3da524336e23721c7617137d0d8f0b3da4b748651b9d60f505c3c22e1617071f440f170325fea0b16ff216e75446e4faec16fb085fc041d2016f70,0x70b9b85ccc02e5e3e88b4885cadad03a108421085fc485c9c217236b1e885c7c2e36678b738583f044639ce1305c5c1ac1f8816937b82cce010986b167b499a6,0x1a3380bb18131cb7071545535c97aea231353dc5e22ebe175b33c5d5c2ea6d62dce1687e90b3dbdc593c21260ba7be8ba59545fd0ba3b582e861173f0b9d816e,0xc2e762705dbc20e3945e442e4a3bc5c1c2dd616c354661b3642ed617671f4408b49c520b4b90b3faa4b165314e21535318b17855116e17c266b888d19c463258,0xc754661b3e05e0c2efe45e45dec0b4d90b41aa4b16571ae21735058dd8c58cd50fb9161b04e22eee3582c42ee6234155108ce08bc82238e442e5d80e0b8385ba,0x85a1d5258b2d8d706a1f922c3e421927248bcd817970bc985e3c8c48bc584d059c39250bb185c2c2dde161b0bad85cfc2e3605e1c8c488649447245c2c2dde16,0x1168b22588b2f8f710c9154423b217c262d46259ac1623120788c633017a30bcfaa0310c9170f0b798587c2ebe17430b8f847645c3c2de616cb54661b4605a7c,0x17c32fe0bdf8415f445eec2f6e118c5a192f45ecc2f5e1189d607883f7a80d01d380a19220bd5842deed621f938a3b22f4ed62dee162d9ea8cc369c811f82d4e,0x1bc508d60b1e84e2fa604b717cf08cc9f41c8f92c5f2c2d088fa80e1c14364445a1723253f2621b257a2da61985f0982d56d744b490c946331c5f1c3d03c4624,0x92c05839b81e233228fa2fbe059b88dc94e211af52582ce204c72dc1c9725a03707112c97017db545fc13dc49241c44b35c05f5d504271de26b82ce468842332,0x9a108cc823bc5abc1bc870991a2108cc8ee3512a82c48f92d02c1c117ef089647dd8855359b83f09cd725a359b81e2332ce2fd65fd1f45f9c812017e31ac1c8f,0x848cc89cb2848600c0bff85eb4210bfa07422ff6d63d0113965199142fee10b7db580fce4c4f9917f36b16fb216d754b62e1b56168cc8b5985a3c8378b318e70,0xbb4b82cd6978cc58fc0c0b85a3320801c11a3965199058b95851cb28cc83c3930f16db16d1cb22466405adc914a0de082633c58c09842ff51e8c0781180b0c03,0x9fd0160788cc86f510c178182b1ac3e8bffaa0b88cca3e8bed8182706e304610dbd217af3b0607c8179f0b8bcb85ddcf40606c02c5b7c20363d4cef8ee07c16,0x2c535c25ae1103075f904e3f42e7413c7060ed0fe8a3585887e1ce134202ec18370c1999e3ac40244302e55102f96402f46179b33ea6b07e082d7e40b37b1ce7,0x35d446e6a7bd42630c6185f33c11e9d62dce185b0c2b90fd0b0e709a0614c7d184f0c25877eb37f27fa3fb7d624938ff69c611dacb72623086183f33f5a05b9c,0xa3116108123439e44778b9d8536c25b6110707618621c3106187f1f40be1344b8861ec30ee2dc7a4ba9acc60684d00c3987a30de186b08409ae0230ce2dc50e8,0x4b35ea53a0e7911867030be47a460fc30be183f0c1985d6c2e7e171b0a6f84b7c22160ec70c558629c0c518627c2e705a320128626c3318970c49846b10c478f,0xc308618370baf85d0c2e3e14e309718443c1d9631f9c100939e460cc7ec831be18db031ae14bb0cc634c319e18cb0c638630c0c5f818bb18c62dc3166062bc84,0x666310bc11131917023580c8980643c0321619070bc0d098306e3f6419030c7f818fb0a5f86631ee18f30c77863ac31ce0638c844b35c0410618c8f48c218618,0x662191b14c423d27d108]) (by decide+kernel)
def stopd9_8:=stops 40 [0x9562fc9022fc911197e4a517e482dcbf244725f923372fc91ec97e48304bf2410a5f921072fc96a2fc911797e4aa17e48354bf2416a5f8938fe4849cbf2478bf,0x90fe3363f99dd22dc46477119a45b88cd22fcce6917e7b748bf3dda45efc1f7e0fff2917bf2917eb07f0af1bc905795e482bcbf1c37921c578e1fc90e2fc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1184 1607 [0x88a094b711448a1500a0480e8444a312cc4c1b34f4898fceec019714fa6b92c3180cbbdfb35bb74f6ec342019701a131228ccbecd60b08098620068cecf61312,0xb80feb492f53592cf7122d4291a22d4d6ec8711ac0a05134412e2294cfa5a88d729acc7870ff1538811fef702d49717b1de1bb3cdf53598c4d004ac8a3df6235,0x621de7d1dea6b3183f02a11ac0a051344141f66ba96e0896b81a0fb81a4bfb3592ea087f86f53dc48a1ec40b1050341f7a92e097dbb04161bd38912e2294cfa5,0x3d9eca7154e8cd9ba22684e23b35d678bd63853644ac52119cc343f4bdc424c296fd8351de8a7986211f835007ec8a5b2fb3588b0ab986900f384d07e877114a,0x12e3cc7b366cad1211ccc343f4bdc424c0b53e96f5820742106e6694e85ce88f4521da2e8bb0a1ac1f88f7a82130ef8a4f929d4fa07c77ab444d047f2f125c0d,0xe77753a02bee4eeb56a5c898fa4c467219a71d49401cb76b3fa484858015f02db82d4fb1688039613443f26ea2ae91a538b5744015f09a1390ed1759fc1dd629,0xf87384d35a225791fabbe88bbac26ea0b3bf50918ca03960ebbad03a89d123a9ddfaa1d120b2cbae2add5ce80e59dbbac7eea213bf50a998ca4974072d49dc0e,0xaf2eeb3064ae7c97179e527bb901cb7f52136e090f042581ecc0b76015f1df7b7ed10072c087e69d471da94e2f1d10057c04e73b5dd5ddd2de7595ce92da7221,0xc424c22e9f4b7ac772707e284092f8ff469e2bbac7a4d5676fba2ecc72435d41f88f7a8213093b31c9c74f6277454efbf6cdd6cea86eaf64f7558773bbb9de2e,0x8c1b744a1d402edd521d12a3aef75ddce833f0e89013ac77f1249709130cc16fc77c30e8ee8dd44b911d433aaede759e404eb43f1131f9c9ac6e48bbac43f4bd,0xef2591f334f7505171c480068d8c35d4012b0a1c3d93f6f43585013705c7ec01a3020079c5f61eea08026e318803467620d60b0701631ac011f0040623e4b005,0xcd7112cdba020e203460d6140c4c1404bc6b92c068f00d180516a2148a3efe94c6080346117dfb45f7ad009b905238245c8068d8c10514012e40cd6333e94379,0x75fbfa54268917de18c4bad7bc0a4b048f90097b191a229f759e1ac01e70da568968097838ee3334400f381004bc6342682ec2d385bfc444b35cdba468837969,0xa5eb35f1fed380cb8011f6b403f64bdc401973b11df45d68c623b809b9497f4d7072eb463119851f6668200f38acf0d6bde03ce8b4379768117846e809b84151,0xef9f74e9d3e500fd]) (by decide+kernel)
def stopd9_9:=stops 40 [0x5145f82a45fcaa45f85bd22fc306917e10b48bf107a45fd4a45f86ad22fc2d6917e7a917f9a917e42916e02916e02917e1e348bf7548bf1548be15489f1548bf,0xc8dc517e28816e00516e00517e283c4bf7428bf543faa145f8a1a32fc414517e29217e28c7cbf10d145f8d28a2fc51ef97e45a28bf144f25f8a1332fc2547f09,0x5662f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1719 1736 [0xfa161ce1314024bad00882af6befb0f067f6b5a01253e975a074210bf88288f41f6cfd603f04463822fa08787384deeb006cc75aef0ff2dc011f217533a81c94,0xe41281a00f386ad1efba9f40be1330e8ccb504fa2a8200f3801a318c0133243441bc9885531d496268503441bc988d7a8208034631eba80256a9ee2f3d897ea1,0x4ed401632c327b01e70502834e00f395da6da45d36e9b122bd27b128034605c3201971ab28f3b519ad9a4beea7be2ba4e5154966b80346a8e9dc721da802c655,0x1e89a7ba84d23a33004dc204c60b0065c90d10026e262154c7519d42bb083a51d3ce9b738eb0ca001a300f3900cb8db9c748ed467b648aa4b35c01a35488ee3a,0x86f60ea2164d77aeb3a43441bd8bacf13b1f3a4ba92ea68943a4ba0dec9da7112c422d4d77ce91a1b803ce111ae26731d437893b19e5a827d0079c22598ca81d,0x6789a6bdee94018f0bdd0f92e4bc01133c764ba152274173341fa774b600f3aa00978c60b007ec90d3e803cea8025e10263a8ee8cd106f5ee892de3a44481a1b,0xf88808f81216b1d13b96fe51e85213414a6b70857235a011f00b9e4a14a7725f68ca8265f2cff6e546305808f8987d5b448d004ac069ecf653a4b509a137b6ad,0x1de14ff0a8011f7b176e50a8025c5128023e3e94b735c10935165c198fe6b29d125052b8040c10b60011f63550025c2328bd0023e2a17d454f551de6fe2276e7,0xfe2314512880454fe9d9c286e6fe53854065d39c284c2ca7d37f1de7f817d8bb70421191e008f85eedd16849814b621887d85f04a5b8023e58c0983018a7d37f,0xb9514fbf83682cff0a3a99d9ff9edc422aa21051e82142dcc7093f094fbbfdbfb161fe63a35827d2efe0b2db863a0a4f0214be5ede94dfd1fe7682edd2063c59,0xf5ccd336e4edd2003667784384d9e02665a24f616fd8b1de036608709a054e36f167f9401961ca800b4c7f809bab7d388248cce2c453e823bcb7282124e3ffd9,0x45bc11a01b308de745c377803068709a794b6806cc277853d441319e16b6453ebbc3fea5b97d8bdfc271623e96a00d98419eadc43fea131296e08d874568916,0x60bdd80ea312390483e91f6f11462147dcfe02e759dea49f85a380a6300c184f05d3221c9a614402137da5dd42e802ee7aec3527d5c24dfc77853fc285b97d8b,0x7f6f40bf6a3b96c43d01c7742ea91600d982bbc3fea5bfb3da9161ac420b2a77fd37f0dc45dbfd0ff074617e96e145fdbd491cf552ba49dbf45a42b649d17420,0x7d05828177880e7845036e27fc7925d28036e056b8fbd651da0fd515cd316055d0e3a75d01cf257533aa1d5eeb075a3a0e9d94ea301b726d2974c3a820e90851,0xe05db2fbe7c79d67dfc663b94858ca039e48a2965d74858ca036e4b5d3c024b50588a1ec51fec0a3efd8ef744be61c0f37c48039e0b4b0533824ac020bae04d6,0x7d34b73fcc701831ac167d28146dc31c289f48ba81d7b25c80c1b7f0a6b82edd14114f683dfb057b1f6a9a0abdfb4c84a8d324ce0d200e782d3c14d6092f0036,0xb398ba6ac9c727b1929f41de03662de9c177c023e01333572d94957523aa9d66cdd93e5b3a5f60b07780d9854e023e413f8a56eec4224dd44ebd93667f0997cc,0xc023e01633652dcc9c755bac5d66e9d95a5ebbeddfec9cedbebdf74047c032e566561929394d60b3e948d006cc80d29edc3fc1de201b32011f1bfb3c9b916b25,0x7eeb390ecc932dd303b6fafc5d4032e5ae57390047c03662fbf7ec2fbf60a2803665d684fc947256cabf2b3cb692ddcc6d35a4e493dcc95de50a6f5b842f8178,0xac1685de6fe094b7287fa17bb0047c097d82fe822e06e08985f7efd850ab92be4b995ae57397025c7990a6c09cc27c590a73010c6011f080b19c0971e553ae5d,0x47d4402f147d011f01a244de8a11f4a71e097c01808aa6b05ab7551de6fe4d16e1fe00bfe29f53316224ac936651c62c99]) (by decide+kernel)
def stopd9_10:=stops 40 [0xfc5322fc2ec517e08517e2a517ef8517e282dcbf239145f8a0c12fc5782fc24c517e10a28bf1420e5f8ad45f9178a2fea0a2fc506a97e16a28bf1478bf4428bf,0x503fc41fc0782fc004297e03517e02a17e187fdc3f878b22fc107897eeab17ee9917e176e8bf04e8bf8c71fe3147f33d1fc03a2d47647f8c31fc5562]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 1715 1312 [0x81e1022c047c7d1e570f29877eb37f27463f41fe5bebc7474e350047c7dd60b7b8542c8d61909c7e63fb808f900b18793dac5bdc3ad6a8cd1945887e2f7011f2,0x61e6f02ddf6e879ac2c11a8f0b7a90e84023e678d9785c309cfcc7e7e9e4047c3ade1985f099ce24023e46331c799c7d37f1de0f318ff0797d6e20796c8704c3,0x3c6ffc37eee715bc79c18efeef4aa13a059c75dc3a66372dbd04d69a6feef41380c18d60b3e8f43aa5ba7613a1e830f3f879ec7d43ae61d2f3d280c1879dc3ce,0xeeff2e3926b740f5587a9d1f4e0e7d07a8c2c1e9f6b37f1de23d1e130ef1a1c00b8c5b8f4d843dc4b5a4fa3d2e3fdea108a68a70711e9302c7a3c3d163fcd5a6,0x6badc7b4c207b3c07f821e170ef3a1c07ea29c5c49638b6135591c0323e7166b37f1de7f96e3d9607b1c2c7b0c3d7e0d60b103d7606dc431c7adc3d661eaf02f,0x82dc7b8c2c04dd4fe9d0f6f8fa38661c2f267075ec1b8025629d08154962cffe705ea3f7f113e886383942cdbbd423e94e3c6df1c59ac3ff7f3e8f6d92164b8f,0x1eff0ada917e30f7db58f7b8fa3de607bbc2b7f10f67add52127dd650b202fd61eeb21d7f0e9b9e94dfd11f05dba29d1a1621ee71f4dfc779fe231e1b33c77ac,0xf107c1df4719c38c61088f8bb704023f163d764ec1e1f0ef7898016f8ffa88dd0fc9c3fed79671d830e9d8dca8271fa2582cffe709e3eb43e063e9bf8ef3fcb7,0x52dc7c9c7d1f23242c771f1f3bd1ac1606803664221fe21f1b16e2806ccef6784e3e2e1f130f87817f5de00c26804436eaa2103b0e1e9bfa8f85b98e23e16077,0xfb0b150f6174d095965de1ce13c702030f95b58b7d81d8b0e9f82d8e7b8a2dde1ce1351e3bc6a0bc500d99df501e1c9a11f4a71e03667784384d9e2cd66fe1ff,0xb1e2da01b309de14f5104c67a1f431f5de1ff52dc7cfc0f9d81cb30e5785d508036647d1f370f998100d9907f9bfeb0c7a7423e5ed65b81343bc101b31f75a16,0x80731c3986164fe4d92869018309fd1ca0764d4d083ed4efb8523b81f25c978cc701c2f58fa385bbc8d37fa94e234036677b3c6ccc2e180d99de00c1a1c269e3,0xf22dc0789c3c0e0430561f5b7d10b87384d009ac7ccc8fa26fe3bd03da6fa3d4e8f1f5707f8fa98b72de8794c8c4b71f4f21e2308f01876fd3fd4c0eac920fa5,0x22c10fa3b59380256fa8521e6b6b760f158782c23510fc44c7e726851ff69a09c7e85ce8278e02cdfc7787fd4b71f6301ad3add9f4779bfa17b741fef75d41f5,0xf771ac7dcc7dd746f96840208fb78d61bc960aa217f47aac0e9083c5e171e0f0ee19e80ecbbed4772d887a031c0b00b37f1de1ff52dc7dac3ece1cfb0e148381,0xe0e6b80fd7807eac3f4e1fa30fcf87e6c3f2e1f9321f8f0042e1f8b03b461b670c3385d8c2a26bee99b2b1c8fc3b18fc187ded2c50fbf807dec0a1d9f7386f11,0xf97cfeaf3a2c5356f31fd30fe781c41f7f4bc2a26b06087f2c086fd701fc76b48c71687f0c7d0dfae0bc7066f047efdae87eecf79c7edd4d0fd98d61bc4769dc,0x350692f2f0c7a88663f761fab0897a388d7a98ea2a887e9c3da9ce4bcd7a98cd603fbe5511cc7504d701fa3207b8e6b059df07edc807f6c869a35c7f5c0fcf87,0xed71ff3013b804bc0a07abfd50c3f81a124028f0ff78d60205846b92c028f00816434408ff58552592e84d15c4d098fe8978cff8e4b8b0ccdbcc7f9c3fc643f9,0x20c2ede151f0a8dae3a65cabb2af4fbc0c3d414d07202dec2a70b90277100f8806c402ed640261dab10078802c400e20037d1fff0a8b87fec061ef7a07fdc02d,0xf5303440824096a826b8aa63a86f4057e9663870808c20bfcde896408e20436bf452407e203b101b880cc021017880ac404e440464290876dc36e61b6f0c4386,0x35c9663206b103390af506a2206354135c5506a1bc966301901585fea1bea6b82f4102f84d10101387b51dfa1987205b5b106f15496632057102999a25d5c204,0x8cfde0bb0817c409e108023f1ae013181dbb0dbb8622c2ee62dba95c915172081cc3f69fbc023f2b8131810551235ea08901785fea1bd04c57206f5410437d41,0x21c6411642fa240ee16006fef7833c42259af4e04b610a91ad3a64cab723b564104389fe8b037f7bc54fd04812d904106081fc2207b216b1207753a]) (by decide+kernel)
def stopd9_11:=stops 40 [0x2dc0562dc0322dc2ec016e08016e02816e01416e00224b70110b701e0b70010a5b80d45b80a85b802292dc0062dc06e2dc0562fc0322fc2ec017e08017f407f,0x8d31fe3447f8cf1fc59c7f1fd1fcc547f8cd1fd44c7f3131ecc447b8cb1fe3247f2158b720c8b70bb205b82205b90f05b842902dc86a2dea1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 1469 2083 [0x79366e09d7659879b83ccd86c97dfb0d9b14c3a7d00f80c7854e0c36011320d68044027308ad76dceb13e3c8797bde63fb8139804bc5a8ee235c96013980bad2,0x941358801bb003def6aa2101426ea318cc37d4775ec11ba22f8849833273582c661ec22ed3634018f089a2f6a594a79792e01f4632a018f00226760ff2f0bb92,0x35c028f54021714012f139ac160682832649c0f3f2a747b51dc187c07cb50410df53182383ed98cdd8277c2ced3001bb01a00f784bae59879d943a7d02f84c0f,0x65be24b36fbc280b7b5ca0187809dc025e2855501a04381d32e55e98626199bc643d5c96df7a0a97043b8028f00c4ec60c46f6b04fb97a4b51987a1917deaa4b,0x383f7cbf60ca6d75efdfb0bed1412dce86ccad72b64c4b3134cdd37f4dff3c04fe121ebe0f5b147442a7c1536021fc10f6062f0315809dc3ee1f92fb3627dfb6,0x661ae3b89ef3ce1f76d8a065b17d98ea4b2fb6653dd3fb570f62298c506f02bf4b289d33ce1176ff44bf7ae0cae013f73946a22fb19aa9eff2ea0085dae2724f,0xf3592fb0f4314023f2b83338098c149d5c25a0de053e1102940c54e93b380cc6128cca632597deba0b4eae09466531a0df2ca27d4a06227533fb065f6ba294e5,0x27e56ed4415d28acccd220f6b0f9d4f419adefd9ef35c97ed997da2fbc47bf67bc633761174e3a210047e35c41127e520d2ceccaf3504e613d9481ece0f637b,0x9a74f7cda2a92cd7009cdee719f6dfca2853b5142b30aba5f796a538844b35d022594a4664ad27449f1a4461c1ede84efbd2592fbada4a2a7066f012d9141402,0xcfb363ceaf3eccb30f7b07bbb8e92fbf61b3e2d0743f95d0aa34bc220c0cee0113142e5a8050212fa52592c09d427d29118b07b9bde2e7027300ce6c623d8332,0x31854c5d25a35c047734e4a8a2712189d119833d86d2b4a805adec8ba69d12d77d87d83a56aebb7482eb394ecb757b4596535ca07d4f77d8031e131652592e34,0x3764b9d1abad9dc7674e801ef00b58d89427f25b73b5cb30f7f69749ffba63f380b58067f1b660089a6dab4a00dd9cba2a92cd7005adef909f61bde400b58ed,0xae6f2a2580a052e79d3b3d9afeddca2bd87b052873ce83d86b9bc4ed47dd50ed410b6eab8ee1b72a14d2b220f831b1db6f41a0c00898a6335c97ed995136d5a0,0x68b2cab5ca855e5f69a9e6f89e2244d4ccc3e4c1f1ef024befd86d18a154e97844380044c031e145014a8ce383034128cfdeb86f4027e1292ca334a6ce383f61,0x59e565987cb81e70016b00f7aa3ba01133db16aa92cd7005adefbc9f61be6007bc8016b15a4b46ba2a28af48883377050da569500b5bdddbf684dd6665d34eaf,0x5acb2631dc964b8030e199f431d4970748770056c53586f3de6b92c015b00d0ec615a81009f923a2cb35bc807cd9e827701131ae4b67eddca3db168a04163930,0x2318ef50025c2112f25c5e022612cd22c2934ef8d4bcbc068b00898ef885866af90de4b3be028509015f850ac53584a77c647c02bf08318a07b2e20a01870223,0xa6b004dc6335c96cc1a8026ea8f51cd65318ee4b35c5866ae919a01373b31f7cc7aea0095897a7016b6b49dc9d4be3fd016b77ea3b98cd725802d602eb3beec4,0x8ad633a68c7f7198022635c978c0bad20c6877272589ae091d9894fbac43f482a8025c0d3c6084262c1a605558040c111619802d623e4b11718d4551ea389f4,0x80025c8e840026e319ae4b662c9a0137631981410811]) (by decide+kernel)
def stopd9_12:=stops 40 [0xbf0c91fd106497e8ab17e89913e88113e88117e88d0cbf4410a5fa2d45fa2a85fa23c5e8408fe88204bf26d1fd113697f99917e0b317f9bc17e10b98bfa998bf,0xbb3c5f823c4f823c5f9ef05f8429e2fcf6a2fea1e2fc60c7f1833c5f9f09e2fc2e47b0b93c5d85c9e2fc29c7b0a73c5d93d8fe4f678bf1031fc40cf17e88cbc]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 1382 2298 [0x3a602d64c68012e4cca092c7a91d18c52bd0d30282b7a02846b0044ca694d9bb10209ae4ba84d1c40cc6866b5d09a0bd1c463199ae0ca6ec11998c6a5347664b,0xd65a8cd1f4d29e85ef8d7dc7aea2fe0e202c60410047c6b004dc6335c9600b185ed0a17f48480b46a634023e2eb2d4661f3e04409ee63149a33017890a10f4a6,0xabb4047daf239ebe44d7c233e0fb718c42acd6e11260c8e4047c5f7f4bd7494c6026e0b6fae5011f6bf7aca25b8971c514d683b45d24887d9918fef8d00b18ed,0x5f6d407535d0502d45d68222d44229ac21fdb325cfa529fb102096a6b103513daeca744bf7ae515505041dd7d9c89b18468c1f7641ef2f1944a26828d7eedca0,0x9a138fd12e4bf5d5aec5ed4b2e3d388147401131674fac9ceb59e49e3c89b39987e383efc2906f7ec369c2c43f17b808990fb4ec52ea23ced407535d0fb25d4,0x5a10022667ac03e26820883a147599a74dba5f72f2821b74044cec54e8bddf3644daccc3f2c1f86f7ec6f816382add2f08970089900226a8cc0fa1ddbfac02c7,0xd0bdf1a0665bd63ba050844bbb29c4410889d16b4087e990fc9ded4011303f11ee0fb66080376d68012b33a71402d635fa12cc3f3c138fcc7f7016b2001130cf,0x9b8044c9a49d7a6c826e6661fbef7a42fbfb4cc6026e0abb4bc226c022635833011312f44dd134c74008998ba2367413d39136f01fb60fd77b927b00db07cf93,0x946650065c22181a2f6098d0b58b31e892e1ee84121b3a1ac41fc631bd484008985ad18c47b83ed99ac198089929a63013709accba1b759885d40597ebd33180,0xf630a3d11466009b8400d184d3d98d0a0065cbdd40137548710801977bf217e9ed18c01370aa4b35c019747931ec9a94ea73edc89bd846dc1fde1009b839c071,0xefd836d331ce0d3af4fcd2270611bf07fb8df2c289441418e2fe59137f08dd83fcd517b51f9676e5b8feb3c31c1d26ce401375401a31ac379ef35c9600d18068,0xd9d967ec9970fff18c04dc053e8f85c728b00a7c9d8020610638bfae44e1c23860ffb0053e1001036ba292e4bbb4a3b8cb506a080ea6bd401035442112ea635,0xae2044e448ee1233a6201370b9c05adfec85f697b005ac3310af0f7513dbf683531a005ac4b28cc450af4400b5844beda634545a8b188053e51f10411bd99aa7,0x5102fa826b92ea0b4523406973335c960e6e1efb087f6630a2cfdd44225fb06930f4a70e22588c6535c1ccdce8acc2d3a8026ea90e00b5866088c6009b855259,0x402265444e5728138b33100747fb16139f98fce0d360113041da6bbe8420044c3b81f0e3b2e24765e6b12e74594403101a09ae0d426519fb25a05d4872598c07,0xb0801bd8b1be058e0ac34bc228c8069f065d34e9d741983503e23752baadd9780226c8eb7d73addd17ec6608058e1be81017c13b497a010a092cc750e6174463,0x2d6a8cca16188016b5444bae7426805acd6bda068058e6fa3ed6655d2ce97dcbc58df0a0226042b56138f33100]) (by decide+kernel)
def stopd9_13:=stops 40 [0xbfa816e5f8f98fe4e23f9338fe1f23f8a48fe1aac8bf041aa5f85ad62fc2d5917e17616a5f820b52fcae47f2b71fc75c7f10f1fd4f47f3d58bf3cc89f3cc8bf,0x5a8af95a8bf7da8bf093d45d8cf8fe5823f9918fe1da3f8bf8ff1ae3faac8fe45fe0bb5571fe3547fa958afa8c8bf0550af0550bfa928bf7d5]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 1262 2432 [0x1ecc68962cea2a90e200b5aa0ad7998807845f17380b5806a3219835006ecb9d6ce9ac113011365bb6bb3d8cd0ceadbb4d6f3c9c7cc313454eb176a1305fb19a,0x3cb48adb8406c7bc9650baded9f750456ccbdf2c427a24104a6b3de4b23487058a4220880994fc9bd06a722759d47735e4b8d1d7a09f603a00898585f04e7a82,0x27089413de4b02eb48422542fa2969ef258856ec273611d708119f794149fe8bf7cb45a854542d68b4fdea5a7b273891397080f856cc0510951443d52f5ce6d,0x3d25e5a98c11102094c7a45d3e92f2803763581554131d445040f49cd60b3be55a7b2ada647ca3fcbc9fc9c4e8c08158521dcfd956cbc110350adf84e7c23b61,0x2c8c8846335c7f27459141b081981c8f824668025640328aa1bc9755104b8fe81be2684f9c47f0fa06de4e4b8205e148b00b3bd80d41a4b8fe29139ac164beda,0x88fd452241440924d54d7c65fbec5d21141749297a1c121ea34b2d2006f68f86b94d63b8247cd7319efdbfd285ad157f55112c55318ee31f05e3a46c86dc8a83,0xcc382206917a8c8838eb8aa88962281c7eeee47c55319ae105496a7da92ca63d63b883803ae8fac7ac43d39254894008868fa29f6049d603891f094704c4a668,0xe04a5a5c093a05134480dfb692761d5cd70298c033c05bfc4897285a825a9acd7114fa95c0df16edbcea9c06a098c1034770de019e010a145a18f827a1cb2a4,0x1295e2cfba6538fe129efb4051c0f7e073f73cb89a2bd3a25c772ff4028e44b52f568b32dd62112c47703e2a93a514f3a25c0a2774aa128e0833db52bd0205a6,0xca3833108567dc1c095702900a3a5c17da6b04414e04a98fa65d10051ca9c42154964bf38169cbbdb7683fd3d329ac96501475474a492994f098754a50021b86,0xad61bc96bbe086f2581759df1378da36cb050c48b0a91bc496165c96309ce39b85a8df2e5d0828900826b85643792c420104a6b0de4b29c5535820f389e72aa,0x4a3e21263373457a4150cc9346be3029ec547eeba56ca407d48ab92d9c86b94d63b8247cd73187b10a0c7c2d3a55487bc8ab32d84bd84e4d63b8247c46335c14,0xf4fb83a0ada92e3f96f7fd884631770b4b1f585d2ca44231a6627f4abd30e0a1d91615277a751fd7074754ef88c622eb4ef1f1c62c0e8a668fd95765145ad277,0xcaf69de9d2e7074b09aca028efb7be15d83511ae1bd1f4af6d397693a3875a45d31816dbba048450a0688a7d04b504773b7dcd68f56edb6c75ca14075c6f4090,0xd6d5a02efd692ca028e38bbce60caf6cd0c916b942314]) (by decide+kernel)
def stopd9_14:=stops 40 [0x3ac5f849822fc8547f8df1fc215917e08214bf085945fbe0852fc2142dcbf0930852ecafc7f2691fccfc7f1f91fc41d917e0841cbf8dd1fe36c7f8d91fcc5c7f,0x4718ff1c23f860d62fc305917e1761825f820c12fcd047f5431fc9dc7f05e0bf95e0bf0b7f05f860f82ec8ac7f26b1fc9f47f1811fd5046f0a91bc2a47f09]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 1110 1636 [0x841c97d4400a390840fea694e5ea29713792c1691bc49702793020d0837892c513c78fbacdc37cbcb481044f163586fa92c1258a3593c38437823db6292e0e4b,0x954d64b3d251544f465fd54c63b84f3e8f8281891a58873ccf4228c6b5ea0e19870bcb6ba6e804ac88fb3af34110f49e6c4b25cd694b8d343f8a25e95e9013cb,0x4ba67888d4c8877c81ee70804acae0cd64b10ee63199e932e90a27ab39a10eb8447b8c20c31eba1344469e21d333c1edf1ae4b358ee091f35cc64b93d3810095,0xf892e04f4e041a0570de6350d043d4135c37d4012b2106f113dd85fc57a9ce98d044631dc970193db96b3793d981003ae2589acf399795a4de4f3e8fcb44f5e1,0xcb40a3586f258023e3586fa92d8d25c9f1c0327c3204574080fe5fe225d427af08897d4ef88ee07e5d1241810205e88d5c43c66784bc9eac8979566a13df85a9,0x75c77c44dee29d497050fe084e9601d711f27db4bc9f3dacfb54bd4ca7228322c9f5c4fa60713b39978289f3c0a3d19d61bc9609ac011f7a324f96a82794a37,0xd6e93fb89fcc4fde27eb1bfb19964fc6104dee197d7dfa66f09d3c003ae9623dded678caf32f64ca52794813f381073b29968127e30080803ae44fbe35838350,0xb583411adb7f21e71033b5c4047c124ed7f4f09379727ff242c64ff6dfc8f8aa631d70249dacdcdff8597633eb8287bddac3792cef84fc644dee09d3c81ef36b,0x250265344014f821ef0287bfc20ea6be35f4a03dac5d28fa125c36b7a11af83c87ac40d60037747d026b8023e358ee091f35cc62280b14038428032dfe3e12df,0x500631d47725d20509df2a4f937d4972817013d9a5eb5511df115f58fe631dc8fa0971dad18d011b1887dc8e0087e40f81b592849e132e7d43fab92e12b6072e,0x3887ec4c00adc2844193a450242827141195bc9c109630397bb049f7c503e1dc0fcb8cca04c05016d6901a244683f11ca03c500e0de98d25c3780ca06c23d4fa,0x7748141b8112c1f070247cd61bc9620a0cc6f4140ba5808aa6bf78f9dd353e9417837820e338718defa5d0725bb15c44d09c7e2c4051c4b282b092e5b599a11b,0xf81a091a7b82c4508e25d09a13e3810f4c707f111f52f42ef3264d428432077a141da9a104bd4efa1fe5e21650660283f3d45076a66f23e6b25c3792c7c2dee2,0x1f554974831a02070bd47bc97199ac7c3c01038966b98c667d5525d20c68077c2f51ef25c66509e3582f789af52585096c60d50141f897102c1c5525d48]) (by decide+kernel)
def stopd9_15:=stops 40 [0xfcaf47f0f51fd5247f0fb1fc71c7f7d58bf7cc89f7c089f7c08bf0e71fc27c7f5211fc2dd917e082dcbf8eb1fe3a47f2cb1fcd2c7f2611fe39c7f8e51fd51c7f,0x80117680117e087dcbf042ce5fb61fdb022fc1242fee0fe0ae17e207f1008bf041a65fcaac5fca644fca645f85dca2fc14a27c14a2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 1940 1990 [0xdef803de35c9633318142bb59df0063c468840fe4bd4a703442318cd00c7bde08ed161429844063def4a5c438ea20097238333de80a4d009b90bb112c4d31b30,0x17c6b7704d7258025e318140d81c9edc80404bcefefc60e025e35942d8966b82207c8ca948ee08c6025e1ef80d4012b12f4e2c7ac66807bc26b15ef1131f9f1f,0x4b408004bc6377f782c51f4a19cee0e10e635ac968d74634334efef67a28631f7580e1ce634004baa225bb1dcf7a1f2708380097b1a40f57f418d3bfbc7a208a,0x9ae4b004bc63a3477298223e9439801bb003de55101f154e9dca1bc4b86f0551be08c74d3b87d9eaf4ee050d6a60e024627f404407c018f29a537710c6539ae,0xb5e74a9eae402b7c15b6dfc22bc11563188e4c80d98a23c511628877d288349f250fe10143db7fd7287718c04bdf5545fc471eb4040617a08215ae0047c6b3de,0x4614513e289b0026e408e28f7e343e5e4e44c9b3afeaa518fce868896268025ec6512e128937bd1ac9eec4eaedfc9b1c84d0404bc0366f7e31101b36b72664e9,0xfeb15dd88a2fc517646f28b763d3944d90cdbfacd789a134031e0fb3d14498fa3e66d62e3c9264dad36fa79ea66a1928b314578a2ac514e0dab0b0f87384d051,0xd839c278fdf03e3beb40ee6b4ec275b136780a35c146987f0a27c351be8063c01f92e6d593a69ea24a33c519628c714619d83fa38dfd7a06a3b81f4031e44b83,0x97900c7bde87cddadc692d495d1cc9f2828e30fda6ec1fd1cc7af0344512e3eebe924018f01f4728df146dad89f406ecae84a28daf5e2807bc224a9b7d2c80d,0xda4990a3bdf428eb1473bde2a92cd710809a926e5c497166489b4a7469e82402b9c025608b718c04bc6b13b880c7aa2762102ec275f136984207f35c0d108c60,0xfc4dc3991e75fcfc809b902019e31809797d480dc044079def009703e76a8025e0079c6b05ef135ea4b0a3ed8c28f714799d84ece26d700809797bc025c8400f,0x1ea603de1dcf78095844225ad72fd4012f080f7bde846319a1f43270a454c524ca0a42cbe8009591cc7af1290722903147f844004ac8e468896068025e3de87c,0x48f8a70de02210df35e08c628063c1f679af2a84a2d19b7cecc7948d8a45c2c4063c1f0060c8e134f0a43d4d081dea77c0f92e0fe3328ff0147985a452261452,0x938a48c031e0f813b589b7c0526e0a4cc3fd46fa1191a6d091e7279e9292f14958580c783f507f471bfafa9df290307ca49c52462d9ac400c780fd45707f4021,0x595cdc80f78411c2681290700dd907ca49c5246a8529e294b0ee8b6524e29236b43e8e1c19866683f0594a38a50c3ba1a89149f8a4ec3ba403de1341fa01bb14,0xe20973d0a5bc20e830b83e4363d4c018f052d60f852ce970a58d2f0044c52be295b3b045ae6a5dc17291354fa51ee03e1bc147a880a55c52a658c437bba076a4,0x518826c3fc61fcf00a18862c2ce93929e526b49ad640a5bd4c5615e6097f002860757009461aa0b94bf857da614bd8372977086de912579d852e6108dac2e453,0x14829c34bca6fd2e13b9826eb14dd8a6dc536629af14d58a69c5346299f14cd8a65c4cfe265b225e3224b312498299300ece298f204a62c14c38a60c11b79591,0xcf233cccf27200fb82e7c15ee098300286075b0aa6b1014e7914ed8efd9d2842395929d7533e94e98a73c5256128c7145384203e05396029c7080fb8a08c4fa6,0xfae27bf053e60a7bd2ca7adae53ce27970937189a0c4cbe125cf124b80a78c6329df047d6411b9911538827c3fce1fd322564969df65c09ad24363d5acd7f366,0xe8be4242a0b53108ef9af7c92a030ee07c9725e332a07096fb3dfd0a4a74c5406b364d653fe41bce4ee4378ca14948b8a2ac053f63194fb8286b0894218a09c4,0x8ee6335c96333185466fa54660a4bc2ca32c515e2a2f0151595825f49bbc15138a88c150f8a86c8dc41d225e70496e249b0542e454262a0f046ee1722ab10519,0x55b9c32cc92a0b0ab49a75ac82b473012303af8c4e9f47703e151fa5c2a3b4bc66546e2a0353fa523628b3545fc1c0974c493e08dec1e455e20a73d1f4b1df35,0x2cb967c7c95218a84c541e298714c18a5cc8265f39809181d8c02267614678401098a95c13bb84a94c549e2a4b152395bc24bb0b400bb8a90d4c8dfd3f22b310,0x4d8d0aa0a54d008999d46f88407c771344012e42844bc97277b137980a9cc54de2a6b732a67153182a5f02f25eb094d63122b710578044c9022ca96c807670fd,0x69f011304b16198ee07c2a834b854fe97802261153da9a10cd000899004ba589ae0206664dcea8022622bb03e9e26dfc953b8fa4892cf989415f601030461804,0x9b4b925f9d854be4470622bf2384bcaa5c2d0d30299702b25c0aa4c206266aa37d0213113bf8aa3c55162a870020656f46310113432ca92a1714c5a9ab402cee,0xac71282b02c278300eb826fb055562aa70553ea63f8cff8e1551a5e7db264e3a4a91d4ca67c533607102bfd2f08c7022ba0404bfc0aa7c04d7e127af03f81f2a,0xc8a99c54c608e1c4bc8b0c41660d59526459559915578b224075dc6c95258a87c543629a714d18a5dd4c2fdc17461fc1f4c0ee6978cbc1618e8051c226f7024b,0xa0ad2f4156182acf13c1aa156584075ca3e55562a9b15538ab1c558645266128d3145b95301d70557e0aaec556e1fc97bc2498624a32a603ae0aa1]) (by decide+kernel)
def stopd9_16:=stops 28 [0x17eabec8bf1dd1fc775917e1ba3f86eb22ff20ff91917ea963f8fa8fe2623f85d822bd90fe09915e09917e089d4bf17d045f823352fcd0f608d17608d17e807b,0x15347f0f71fc3ac7facc8af043f9f1b22fd5859]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 1167 1071 [0x688e2c2458e41e6c8feb84110443ac1527829af14d595be9c6fa5ce940c58aa7bd20fe07c6655b61156ba5c2ac722ad3087d4c379619fb0c118160f7752537cb,0xa7cd9164fb6a9ef4a9655a62aab1553bb992aef1e6c95758ab9c55c69713457134a71fc593edaa7bd2156fa995558aa9c77324cc69725f30926384aa2c054d6e,0xc157b8abcddcc92fb84932c494e54e5c2a8f22a7315378238f1e6c9165882dc2379e19ff204ffd2e21dea654a62a2715118a6dc5366297b24c65469ee663a994,0xa2fc14379225d71255823ef208e4c222cf105d81f570de98680c304e16134b953095167b998e66519d78f855fe4560e10ac0c55fe4526e128d7145d953970abe,0x21f678b270ac3c1f3e8a03843cc54ae2a2b14e39594bfa9f9b21f04709a162202adf5397890c14030f4a6ed510a0ec4ba1fcab4d2f1532b0b0158182a9b148f8,0x5396a68110fa2427cc290f0ee07c2b234b8563e978ccac6c0562ea754201421dd02ec0ff9b2084225c4d0abdc55e60aaec556e1fe9d037c2b1307c662684d79b,0x1042104c48e5c45be67eb477e9814e984ac44c7e727f5dc0f92e4bc66565602b275305db3cd903e26855f604aafd4d14eaa37d0846315e6c87d9ea18a058a8bc,0x5a40450dacef9493b583f1055fef72ac3028977dac0991cd88b8c2216546629cf5310fc39c263df3df92b2f6b42229236b408877a88ef88ac0c4b95638104bb6,0x19ae4b1998cd656762b3777c1dc1a9efc8560e972acf02ea13239f117387595999022ca76c9dd29710933bfad00d39eb489ac4ed654be3fdf5a7be76b26b92cf,0x87d7d8e250698d987d293f6ba92e0e912ff8423a73b91778832cf6a6b3e99318ee4b35cc6330accdf4a4edaea4b83a44bf6108e8c1e45d620c73d11f4c9ac773,0xb97278131c4c9f3284ad67d294b0d4f9a6a5389305851891d588bdccfd683ed3047e6384cd6aa535663f384d15938e924ad2c568e2b431e04959f83588109d82,0xa11d7ba4922fb106987fac3fbef027e99113f6b3364adbdf4a291d43056d6c656cee9242b6315afa595adb5cad5c15a9b195a78444fc2294610f71d24a852b7c,0x1e1023b3117f99f504d7507e0856fe415bdb1ce7099597be81e56ee0dea22b73022863588ac9c528641439922847227c313cd849bfc4d0e267309301b5847e6f,0x71a1989eb48aa15c38ae0c8d688750995958666b2b73159f91597be94a3b5d45fc1d2260708476e0f2303106b9e8a4e93e99358ee6323e4b1998c4529e55104c,0x1f1dcd656ee2b4b263447bf28d64b92c06568e43d034443a9ce4bc9735815a19056564004b99c381a092c8fd4f5a50fb190c178585ccc43ec8c7e72b8b1f4f5a,0x9fad2771131f9c9a11412e085676efeb01d7e6c82a9efca18f954d94b2ad329743ffd922f59df043fc66cd3112b15018f3654bcbcfb242dd45511e14894301f8,0x69823c30791898838cf47d9c65c9ac37af789af5258571ec67d2953146daa4b83813098933c11df9dc8c3c41be7a66c9acef8ee6335c9633318e7d823bb11859,0x350025c32ea68287dac4c499e30fa52ae28df5497070261712]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++stopd9_3))++((stopd9_4++stopd9_5)++(stopd9_6++stopd9_7)))++(((stopd9_8++stopd9_9)++(stopd9_10++stopd9_11))++((stopd9_12++stopd9_13)++(stopd9_14++(stopd9_15++stopd9_16)))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 stopl9_3)) (LA (LA stopl9_4 stopl9_5) (LA stopl9_6 stopl9_7))) (LA (LA (LA stopl9_8 stopl9_9) (LA stopl9_10 stopl9_11)) (LA (LA stopl9_12 stopl9_13) (LA stopl9_14 (LA stopl9_15 stopl9_16)))))
def stop_x_9:=toC256 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:668=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 302 302 668 0x3ffffffff 0x400000000 (ofL [0x400000001,0x40000000100,0x4000000010000,0x400000001000000,0x100000000,0x10000000040,0x1000000004000,0x100000000400000,0x40000000,0x4000000010,0x400000001000,0x40000000100000,0x10000000,0x1000000004,0x100000000400,0x10000000040000,0x4000000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=668) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0x83f86a8fe16a3f9e1fd10ff987f2371fc80ee0077003f8788fee87f143fd21fc90feb07f2c3f981fda0fe107f1371fc25c7fb03f8d48ffe87fe03f8598fe307f,0x21fe50fef87f0b71fc8e47f0c11ffc0fe1263f8428fe20e3fea1fc8bc7fa]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1841 305 [0x22738c2cb173a7ac97dfbf753be25154f7e337a0b2e3e2574ec93dfb134417dcb298cbefdfb0bdf3daa9ef0de23dcb458ffbf7eead1f7efdfb319cd2597ecc69,0x8545f677cdf2c8f9efdfb3be53daf7efdfb37c7fad9650bec2882bd8510a3ec0d595ec379522cb72efd2fb3be1bcf78a3e5d7961516a2143ecfa531a0f8943ed,0x6591f42698d6a9292c4be7df8c47dfbf7ecf7a4f251d37bf74c6b0c942fb0a2bd88bd854141f750befdcb97d8c5a377723bae5f677c379ef147cbaf2ca8a23d8,0x7fb56e5228a5963e966929ddd3dfb5d64ef850a8f66ffa542682bdca833efc66f1f7f53f9f7a56e9bd2f338fe97d9df23f52597de1bcf7efd9df289a4a2fb379,0x8f84b947d85ef92c2bbfb06651f62077be65d1de53a4bfc746661c9ecf7ec2817dfb45f6bd854147dfb1f7169df282c5d88ee3746224aa9f7efdfb15464a845f,0xefd99765ba20bef4d04a0b2d47ca1af3ed3793df0bdff67b0453d8577f60cca3ec2f7c77bee92e48c8ccd89fbec379ef0b1f0a12fdf7cf6bdbbfbc37af6a5f7c,0xbec12764b2933e47da5169f7eea77f8ba90bde57265157b1165fb8f81d327b7a67d850bec2817dfb45f6bd854147dfb1f61977bf45d178748d92aa471e4f19f7,0x7ed7b126902af6157bf682d36e8da5f7acaba59d2eebd76b3bb5d21a4a192d25e893264d6939a4f8941652d98064a17d8502fbf68bed7b0a82af7ed25ab69174,0xc9f528bc9184abd21583bacb53be5d48c2325422fbfdc33291452cb1f5134944ca4f7ee2392ca7446ec974f61703a77cbefda2a2a3de051f628a89647fda2fbf,0xa46a52894de54a955e57e99ca573bb1ddae97df7ca48c942fbcb2349ee5963e55824bee64926ec2761babda0a9157b12fb1288510a3efd897db1746c3a43f272,0xe4c66f934971ff7efd9df28140e3ae9dd8e909255c98926dc9e926ff72fdfbf7efdfbf7efd9efd853dfb0f3a7dd40ed0768bbb1ddae91f254497f26c49e7282c,0xf92d84d073efdfb3be523413dfb123e1ef129e250bb0de933b11dece91d25ac99f27349fd3ec3df2dca8132d70969267692a2d44290a3760bbcdd22e4b29973e,0xd4bcb1c69a6a42fbf7ec28f9db8e91d253499b273c9fd28b4ab532d8a90a4a67792fbf7ec2fbf60a29354a30e8c9da0e90524d498326dc9e5285497de553265a,0x777ba50497327048a5320d872b6ca67640a142b32a96aa7bc378a258c7d77ca3872159b6538fd8d4c6efef0de814b9496523e2631a8a9c98ee92f217be54ef8,0x5d3bfefdebf6847bc3789a63b466a88f94d65f663405a5abe50fb6ea5cc9f751dd65ec9c927fca2b296c98ec895c665b43355c9516a214bdcb1298d1dfa9a6a5,0xf7ef97efdfb1344bdfb0505dd116f748f93024d893fe51a94c2548931dc92c64cb6f25f29b1e7d877ca85d154f786f453dfb971f2bf9fb7dbb33edcb9c72c0a5,0x4ec944e65d5c9606592937b8b3ee3ef1cbef3ae5128bb163113de101250499f274ca2132eacca31ebc9a1bfdfefdfb3be5767a749a93264e3942a52594ee5539,0x22564e4905a594b5e0c9fbec379ef8f92cbefbe7b1053be823a4dd90a143792cf67bf61523bfec379ef10bbab9d1c3b2e4c74df61dcce853524b2a20e4a3934a,0x2a27e4c193ba50a94c665d7a96825b0937fb8fc0530aceb95144efa2724be93ae50794ba65d7791be95ec8f9bfdcb29ec429df8f8294bb01d6625e741d4ef875,0xe542d314ccb453be1bcf792cbee3f1f29dff615147b4ababd8534eb446538955e56d96064dee4ccb285f6165c288a77c379ef11abb31d2bba26a747b3a42484b,0x9bd33c67bf635a16d26d4a0f290ca912b44afd2c8ca18f94ef9bfdcb5ec42a458fa6741519dd668744f6e9bc87925642d4910b09d68dca8532ec5cb652e14a7d,0xa0e8b385cfbc5230a4e7944652e95565dd9e907a2461a931e8b3ec3791fa92cbefdfecf7f7c0dea5a23f2e83185125b3c0e7df8cdeccbb942a42a2fdc067de4b,0x597dfbc4ef94f7afd9884888fa35a875bba6f90e97de4b1341d2670f91c623efde61ceb4be55695de58d967e41e9937c37263d1e4a8a3ef09ba91d37bbc47509,0x9d065f9984a61c98ae63e99467609f7efd9ef103ac1d7ee9be83a84d07539c667df8c519d27a4a3d29d4ac32c14b312d54e33223e92a26931ea726f29df23f52,0x3b55defe57733a17d85f72cb1f2e87763abb3bddd23648e90999450497d854ca2c64c0932e4cf946cc9ff2944a8b2b64b1b3df6d25b5961a4befdb992576a5e7,0x2b4ed285f65dd30ea0750ba2675014f794593ad9d84ec6768]) (by decide+kernel)
def stopd10_1:=stops 3 [0xac3fb21fc2ec7f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 198 340 [0xff03b9b5877583bbc7bc43781d0ed6ee4bef91f0384dac770d0b4b877dbbe4b0338dac0c0b3b85f582ebc4b85b999877bbbe1de602d2dac7706fb12e0c4e1994,0x4cd823fc81f7c0e5e06ff083598193c0c5605eb02cf8a7d4f7d079183b9c1dc642f7878f8d99483c6c2961e2e8f8061f80f1307878fa90f0b07838227c1e060e,0x961e660f2f0795bbe07939077383b8c1d1e0e8b0731901c9648385c8370c1b3610d47068d8343c219d60ce70643840c5708181e10bef05d982e0c16ee10b4f08,0x79380e930733901c360dd31df0d4b020d13019de0c8b01826770bf305db81985bd842d4c141e3be0fc61dc1c0c4b83178665fa1e460de7bc8fd4]) (by decide+kernel)
def stop_d_10:=(stopd10_0++stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LA stopl10_0 stopl10_1)
def stop_x_10:=toC256 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:43=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=43) (nx:=stop_x_10) (stoph 28 305 [0xf7efdfbf7efdfbf67bf614f7ecf7efdfbf658cfbf7ecc69]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 12302516365513740608
def wit : Circuit := ⟨[⟨.or,[1,3]⟩,⟨.not,[1]⟩,⟨.or,[6,5]⟩,⟨.or,[7,2]⟩,⟨.or,[5,2]⟩,⟨.and,[4,10]⟩,⟨.and,[8,9]⟩,⟨.and,[11,5]⟩,⟨.or,[0,13]⟩,⟨.and,[11,0]⟩,⟨.and,[14,6]⟩,⟨.not,[16]⟩,⟨.and,[17,12]⟩,⟨.or,[15,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 8) (p1 := 10) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127870__k14

theorem PEqualNP.Outside.V_meta_127870__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12302516365513740608 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127870__k14.upper, PEqualNP.Outside.V_meta_127870__k14.lower⟩
