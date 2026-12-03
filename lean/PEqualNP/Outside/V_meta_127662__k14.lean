import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127662__k14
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
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):LN->Option LN
 | c0::c1::c2::c3::rest=>
  if Nat.blt c0 c.2.2.1&&ab0 c pq a b z u v c0 then some (c0::c1::c2::c3::rest)
  else if Nat.blt c1 c.2.2.1&&ab0 c pq a b z u v c1 then some (c1::c0::c2::c3::rest)
  else if Nat.blt c2 c.2.2.1&&ab0 c pq a b z u v c2 then some (c2::c0::c1::c3::rest)
  else if Nat.blt c3 c.2.2.1&&ab0 c pq a b z u v c3 then some (c3::c0::c1::c2::rest)
  else match rest with | h::tl=>if ab0 c pq a b z u v h then some (if Nat.blt h c.2.2.1 then h::c0::c1::c2::tl else c0::c1::c2::c3::tl) else none | []=>none
 | _=>none
def ab2 (c:q0) (rl:Nat) (p q:LN) (a b z:Nat) (u v:B) (m:Nat):Option LN->Option LN
 | none=>none
 | some hs=>if Nat.blt c.2.1 (Nat.add rl (Nat.add (o8 u) (o8 v)))|| !(Nat.beq m c.1) then some hs
  else ab2s c (p++q) a b z u v hs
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
def ab8 (c:q0) (T bm pn rm:Nat) (P Q s hs:LN):Option LN:=if !(p7 s&& !(p0 T s)) then none else let wi:=s.map (ab7 bm pn rm P Q);match ab6 c (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | some (_::_::_::_::hs')=>some hs' | _=>none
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
theorem ab2s_ok {R T t k nx pq a b o u v hs hs'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v hs=some hs'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases hs with _ | ⟨c0,_ | ⟨c1,_ | ⟨c2,_ | ⟨c3,rest⟩⟩⟩⟩
 · cases h
 · cases h
 · cases h
 · cases h
 · unfold ab2s at h;dsimp only at h
   split at h
   · exact ad0 ht hn nk (ba.mp ‹_›).2
   · split at h
     · exact ad0 ht hn nk (ba.mp ‹_›).2
     · split at h
       · exact ad0 ht hn nk (ba.mp ‹_›).2
       · split at h
         · exact ad0 ht hn nk (ba.mp ‹_›).2
         · cases rest with | nil=>cases h | cons hi _=>dsimp only at h;split at h;exact ad0 ht hn nk ‹_›;cases h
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
    exact ab2s_ok ht hn nk br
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
    have ⟨ho',h6⟩:∃ ho',ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs)=some ho':=by cases h6:ab6 (q1 t k nx) (s.length - 2) s [] wi s (ab1 wi) 0 (0::1::2::3::hs) with | none=>rw [h6] at h;cases h | some r=>exact ⟨r,rfl⟩
    rcases ad4 (c:=q1 t k nx) (rl:=s.length - 2) wi s [] 0 (0::1::2::3::hs) ho' fst.symm hwi ⟨Nat.two_pow_pos _,fun _ _ _ _ _ hw=>by cases hw⟩ h6 xa hxa xc hxc (by rw [ea,ec];exact ac) with ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩ | ⟨pW,bW,kR,h1,h2,hpm,hkR,hpk⟩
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+72,ws)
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
def g_bank:List (List Nat):=toC16 [0xffff000000000000,0x8888888888888888,0xa0a0a0a0a0a0a0a,0xfff0fff0fff0fff0,0xff00ff0000000000,0xfff0fff000000000,0xfafafafafafafafa,0x7777777700000000,0xaaaaaaaa00000000,0xc0c0c0c0c0c0c0c0,0xaaaa0000aaaa0000,0xaaaa000000000000,0xfff0ff00fff0ff00,0xaa00aa00aa00aa,0xfff0000000000000,0xc8c8c8c8c8c8c8c8,0xfff0ff0000000000,0x3333000033330000,0x3330333033303330,0x888a888a888a888a,0xffffcccccccccccc,0xcccccccccccc,0x3030303030303030,0xccc0ccc0ccc0ccc0,0xf0f00000f0f00000,0xcccc0000cccc0000,0xcccccccc00000000,0xffccffccffccffcc,0x8a8a8a8a8a8a8a8a,0xffc0ffc0ffc0ffc0,0xf000f000f000f0,0x2222222222222222,0x8888888800000000,0x8888000088880000,0xff000000ff0000,0xf0f0f0f0f0f0,0xcccc000000000000,0x7070707070707070,0xfff00000fff00000,0xffff00000000,0x4444444444444444,0xcc00cc00cc00cc,0x3333333300000000,0xff88ff88ff88ff88,0xc0c0c0c0c0c0c0c,0x7777000077770000,0xfff0ff00ff00ff00,0x3f3f3f3f00000000,0x8888aaaa8888aaaa,0xf8f8f8f8f8f8f8f8,0xfafa0000fafa0000,0x88888888aaaaaaaa,0xccccffff00000000,0xff33ff3300000000,0xbbbb0000bbbb0000,0x2a2a2a2a2a2a2a2a,0x4444cccccccccccc,0xff00ff00000000,0xffffff00ff00ff00,0xf0f0f0f000000000,0x3300330033003300,0x3333000000000000,0xffaaffaaffaaffaa,0xccccccccccccc,0xaaaaaaaaaaaa,0xf0f0000000000000,0x7777ffff00000000,0xaaaa0a0a0a0a0a0a,0xaaaa222222222222,0xfff0fff0f0f0f0f0,0xfcfcfcfcfcfcfcfc,0x7770777077707770,0xff55ff5500000000,0xa0a0a0a0a0a0a0a0,0xffc0ffc0c0c0c0c0,0xff88ff8888888888,0x5555ffff00000000,0xffccffcc00000000,0xcc00cc00cc00cc00,0x8888000000000000,0x7777000000000000,0xa0aaaaa0a0aaaaa,0x5555000055550000,0x5050505050505050,0x7700770077007700,0xaa0aaa0aaa0aaa0a,0xfff0fff0fff0,0xeeeeeeeeeeeeeeee,0xf00ff000f00ff00,0xfcfc0000fcfc0000,0xbbbb000000000000,0xccc0ccc000000000,0x3f003f003f003f00,0xfafa000000000000,0xcfcfcfcf00000000,0xf000f0f0f0f0f0,0x8888aaaaaaaaaaaa,0xf5f50000f5f50000,0x8888cccccccccccc,0x88aa88aa88aa88aa,0x7775777500000000,0xbabababababababa,0xfff0333033303330,0xc4c4c4c4c4c4c4c4,0xf000f000f000f000,0xaaaaaaaaaaaaa,0xf0f0f0f00000000,0xff000000ff000000,0x7770777000000000,0xaaaa888888888888,0x3232323232323232,0xc00cccccccccc,0x3737373700000000,0xff000000000000,0x4444cccc4444cccc,0xa00aaaaaaaaaa,0xfaf0faf0faf0faf0,0x33330000ffff0000,0xccc0000000000000,0xfffff0f0f0f0f0f0,0xaaa0aaa0aaa0aaa0,0xaa88aa88aa88aa88,0xffaaffaa00000000,0xf0f00000f0f0000,0x8a8a8a8a00000000,0xfafaf0f0fafaf0f0,0xaaaaffff00000000,0xc0f0c0f0c0f0c0f0,0x5555000000000000,0x8888ffff00000000,0xf0faf0faf0faf0fa,0xbbbbbbbb00000000,0x888a88aa888a88aa,0xff88ff8800000000,0xffc0ffc000000000,0x5555555500000000,0x5050f0f0f0f0f0f0,0xf0fffff00000000,0xff8aff8a888a888a,0xfa00fa00fa00fa,0xa000a000a000a,0xffaaff00ff00ff00,0x8880888088808880,0xa000aaaaaaaaa,0x8080808080808080,0x5050f0f05050f0f0,0x8888cccc8888cccc,0x88888888cccccccc,0x888a888a00000000,0xa0a0a0aaaaaaaaa,0xc0c0f0f0c0c0f0f0,0xaa00aaaaaaaaaa,0xaa00aa00aa00aa00,0xff80ff80ff80ff80,0xcececececececece,0x7777555500000000,0xc0c0c0c0cccccccc,0x22222222aaaaaaaa,0xfafafafa00000000,0xffaaff0000000000,0xff0aff0aff0aff0a,0xdddddddd00000000,0x808080808080808,0xccff0000ccff0000,0xd0d0d0d0d0d0d0d0,0xaaa0aa00aaa0aa00,0x3333ffff00000000,0x88008800880088,0x5550fff0fff0fff0,0xc8c80000c8c80000,0x2222222200000000,0xf0f000000000000,0x50f050f050f050f0,0xf000f000f000f00,0x8888aaaa00000000,0x7777000055550000,0xf8f80000f8f80000,0xfafaaaaafafaaaaa,0xfff00000fff0,0x77007700000000,0xfff5000055550000,0x77770000ffff0000,0xf0a0f0a0f0a0f0a,0xa0aaaaaaaaaaaaa,0xffccffcccccccccc,0xaaaaaa00aa00aa00,0xc8c8fafac8c8fafa,0x88880000aaaaaaaa,0xbbbb333300000000,0x70707070f0f0f0f0,0x2a2a2a2a00000000,0xffaaff00ffaaff00,0xffc8ffc8c8c8c8c8,0xfffccccccccccccc,0x88880000ffff0000,0x88880000aaaa0000,0xbbbb000033330000,0x44444444cccccccc,0x30303030f0f0f0f0,0xaaaafafafafafafa,0xff33ff00ff33ff00,0xeaeaeaeaeaeaeaea,0xff0fff0f00000000,0x4444ffff00000000,0xcc44cc44cc44cc44,0xa0a0a0a00000000,0x3c3c3c3c3c3c3c3c,0xff70ff70ff70ff70,0xfaf00000faf00000,0x3330330033303300,0xffff888888888888,0x8a8a8a8a0a0a0a0a,0xf8f8f8f8fafafafa,0xf5f5000000000000,0x8c8c8c8c8c8c8c8c,0xeeeecccceeeecccc,0xfcfcfcfc00000000,0xcc00cccccccccc,0xdddd0000dddd0000,0x505ffff00000000,0x55550000ffff0000,0xfff0fff0,0xff30ff30ff30ff30,0xfafac8c8c8c8c8c8,0xffffc8c8c8c8c8c8,0x8880888000000000,0x2a2a2a2a0a0a0a0a,0xfcfcfcfcfcfc,0xeeeecccccccccccc,0xc8c0c8c0c8c0c8c0,0x88880000cccccccc,0xf4f4f4f4f4f4f4f4,0xcc88cc88cc88cc88,0xfcfcccccfcfccccc,0xf5f5f5f500000000,0x2222000022220000,0xff22ff22ff22ff22,0x7777444444444444,0x3737000000000000,0xfff8ff8888888888,0xc8c8fafafafafafa,0x77707770fff0fff0,0xfff0f0f0f0f0f0f0,0xff88ff88ff00ff00,0x6666666666666666,0x8a8a8a8aaaaaaaaa,0xfcfc000000000000,0xf0f0c0c0c0c0c0c0,0x3737000037370000,0x8888aaaa0000aaaa,0xfafafafafafa,0xc0c0f0f0f0f0f0f0,0xfafaf0f0f0f0f0f0,0xfff3000033330000,0xc0c0c0c0f0f0f0f0,0xfff00000f0f00000,0xaa88aa8800000000,0xcceecceecceeccee,0xcccfcccf00000000,0xaa22aa22aa22aa22,0x30f030f030f030f0,0xf030f030f030f030,0xccc0fff0fff0fff0,0x88808880fff0fff0,0x777f777f00000000,0x88ff000088ff0000,0x7f7f7f7f00000000,0x222a222aaaaaaaaa,0xffc8ffc8ffc8ffc8,0xfff5fff500000000,0xaaa0000000000000,0xaa80aa80aa80aa80,0xffff000f00000000,0xf0f0f0f0f0,0xff77ff7700000000,0x2a2a0a0a2a2a0a0a,0xf0f0f000f0f0f0,0xe0e0e0e0e0e0e0e,0xcccc0000ffff0000,0x2222aaaa2222aaaa,0xf3f0f3f0f3f0f3f0,0xfcfcfcfcf0f0f0f0,0xc0ccccc0c0ccccc,0xf3f30000f3f30000,0xff44ff44ff44ff44,0x2a002a2a2a2a2a,0x888f888f00000000,0x3737ffff00000000,0x404cccccccccccc,0x222aaaaaaaaaaaaa,0xccc4444444444444,0x5555cccccccccccc,0xf7f7f7f700000000,0xf8f88888f8f88888,0xfff0ff00,0x3a3a3a3a3a3a3a3a,0xcacacacacacacaca,0x888888888888,0xff77ff77ff00ff00,0xcc00cccccccccccc,0x7770770077707700,0x7777770077007700,0x3230323032303230,0x2a002aaaaaaaaa,0x5544ffccffccffcc,0x888a888aaaaaaaaa,0x3330333000000000,0x3f3f00003f3f0000,0xffa0ffa0ffa0ffa0,0xaaaa0000ffff0000,0xffffaaaaaaaaaaaa,0x880088aaaaaaaa,0xff0cff0cff0cff0c,0xf0c0f0c0f0c0f0c,0x33303330fff0fff0,0xfc00fc00fc00fc,0xff330000ff330000,0xf0fcf0fcf0fcf0fc,0x5500550055005500,0x8880fff0fff0fff0,0xbbb0333033303330,0xfff0c0c0c0c0c0c0,0xfafa323232323232,0x8888888888888,0xfffaff0000000000,0x444ccccccccccccc,0xeaeac0c0c0c0c0c0,0xcffccffccffcc,0xaaa2222222222222,0xaaa0aa00aa00aa00,0x7878787878787878,0x7770fff07770fff0,0xf7f7f7f7f0f0f0f0,0x880088cccccccc,0x5550fff05550fff0,0xccc0ccc0ccc0,0xffc0ffc0ff00ff00,0xccc0cc00ccc0cc00,0x80808080f0f0f0f0,0xcfcfcccccfcfcccc,0xffa0ff00ffa0ff00,0xffffc0c0c0c0c0c0,0xfff000000000,0xc0c0ccccc0c0cccc,0xf0f0ffff00000000,0xaaaaaa00aaaaaa,0xaaa0aaa0aaa0aaa,0x404cccc0404cccc,0x8080a0a08080a0a,0xf8f8fafaf8f8fafa,0xff50ff50ff50ff50,0xafafafaf00000000,0xffaa0000ffaa0000,0xfafafafaf0f0f0f0,0xaa00aa00000000,0xaa8aaa8aaa8aaa8a,0x8a8aaaaa8a8aaaaa,0x8a8a0a0a8a8a0a0a,0xccc00000ccc00000,0x5544554455445544,0xbbbbaaaabbbbaaaa,0xfff0ffff00000000,0xf2f2f2f2f2f2f2f2,0x8800880088008800,0x22aa22aa22aa22aa,0xa0a00000a0a00000,0xaa000000aa0000,0xff550000ff550000,0xf3f3f3f300000000,0xf0000000f00000,0xa0a00000a0a0000,0xa8a8a8a8a8a8a8a8,0xf3f3f0f0f3f3f0f0,0xffffff00ffffff00,0xcfcf0000cfcf0000,0xffcc0000ffcc0000,0x7770fff0fff0fff0,0xffaaff8888888888,0xfff0330033003300,0x3330ff003330ff00,0x8cccc8888cccc,0xfa00fafafafafa,0xf8f8f0f0f8f8f0f0,0xfcfccccccccccccc,0xc0ccccccccccccc,0xc0c0cccccccccccc,0xccffcccccccccccc,0xffbbff0000000000,0xf0f0303030303030,0x33cc33cc33cc33cc,0x3f3f000000000000,0xff33ff0000000000,0xccc0fff0ccc0fff0,0x8a8a000000000000,0xbbbabbbabbbabbba,0xf0f0505050505050,0xaaaa000a000a000a,0x70f070f070f070f0,0x707070700000000,0x7070707000000000,0x3b3b3b3b00000000,0xee00ee00ee00ee,0xeeee0000eeee0000,0x22002200220022,0xc8c8c8c8fafafafa,0xfafa0000fafafafa,0xc4c4c4c4cccccccc,0x3b3b0a0a3b3b0a0a,0x7777333300000000,0xffff0a0a0a0a0a0a,0xaaff0000aaff0000,0x333f0000333f0000,0x3f303f303f303f30,0xfff3fff300000000,0xbaba0000baba0000,0xbabababa00000000,0xffc0ffc0ffccffcc,0x3333cccccccccccc,0xa0a0a0a000000000,0xf050f050f050f050,0xf0c0f0c0f0c0f0c0,0xf0f00000ffff0000,0xcc0ccc0ccc0ccc0c,0xccfcccfcccfcccfc,0xfff00000fff0000,0xcf00cf00cf00cf00,0x3030f0f03030f0f0,0xfffaffc8c8c8c8c8,0x888a00aa888a00aa,0x7770ff007770ff00,0x7777cccccccccccc,0x70007070707070,0xffc8ffc800000000,0x888a0000888a0000,0xff80ff80fff0fff0,0x7575757500000000,0xc8fac8fac8fac8fa,0xfac8fac8fac8fac8,0xfffaff00fffaff00,0xccceccceccceccce,0xff8aff8aff8aff8a,0x5555777700000000,0xccc0ffff00000000,0x8a008a008a008a,0x8a8affff00000000,0xccc0fff000000000,0xff00fff0fff0fff0,0x3333330033003300,0x8080f0f08080f0f0,0x8f8f8f8f00000000,0xa2a0a2a0a2a0a2a,0xa8a0a8a0a8a0a8a,0x2a0a2a0a2a0a2a0a,0x7070f0f07070f0f0,0xff77ff00ff77ff00,0x7474747474747474,0xfa0afa0afa0afa0a,0x88f888f888f888f8,0xffff303030303030,0xffc0ffc0fff0fff0,0xaa0aaaaaaa0aaaaa,0xaa0aaa0a0a0a0a0a,0xcccc444444444444,0x8888080808080808,0xddddffff00000000,0xffff222222222222,0x4444ffff44444444,0xffff444444444444,0x3700370037003700,0xc8c8c8c800000000,0xccc4ccc4ccc4ccc4,0x7777000033330000,0xbbbb0000ffff0000,0x3b3b3b3b0a0a0a0a,0x7070707050505050,0xffaa000000000000,0xc8c8c0c0c8c8c0c0,0xffff0c0c0c0c0c0c,0xff30ff00ff30ff00,0xffff00cc00cc00cc,0x2a2aaaaa2a2aaaaa,0xffc0ff00ffc0ff00,0xaaa0aa0000000000,0xddddddddcccccccc,0xfffcfffcfffcfffc,0xfffcfffc00000000,0xccc0ccc0c0c0c0c0,0xfcfc0000f0f00000,0xf8f80000fafa0000,0x80808080a0a0a0a,0x222a222a222a222a,0xccc0ccccccc0cccc,0x2a2a2a2a22222222,0xddddcccccccccccc,0xffffff0000000000,0xa2a2a2a2a2a2a2a2,0xffccffccff00ff00,0xff33ff33ff00ff00,0xc0ccc0ccc0ccc0cc,0xfff0fff0ff00ff00,0x4444444400000000,0xafaf0000afaf0000,0x3030000030300000,0x33000000330000,0xf5f5f0f0f5f5f0f0,0xc0c00000c0c00000,0xcc000000cc0000,0xf5f5f5f5f0f0f0f0,0xf3f3f3f3f0f0f0f0,0x500ff000500ff00,0xf0000000f0000000,0xb0b0b0b0b0b0b0b0,0xeeaaeeaaeeaaeeaa,0xeeeeaaaaeeeeaaaa,0xff000000ff00,0x8888f8f8f8f8f8f8,0xff77ff00ff00ff00,0x3737370037003700,0xc8c00000c8c00000,0xaaa0222022202220,0xa888a888a888a,0xf8f8000000000000,0xf8f8f8f8f8f8,0xff70ff7070707070,0xf0f0f8f8f8f8f8f8,0xf0f0707070707070,0xff00ff88ff88ff88,0xcfcfcccccccccccc,0xf8f8888888888888,0xc8c8ffff00000000,0xff05ff0500000000,0xfefecccccccccccc,0xfffaff00ff00ff00,0xff0aff0a00000000,0xfff5000000000000,0x888aaaaa888aaaaa,0xff88ff88ffccffcc,0xbaba000030300000,0xbaba000000000000,0xfafa0000f0f00000,0xaabb000000000000,0xccc4ccc444444444,0xaaaa002200220022,0xff77ff5500000000,0xff00ff00ff00,0xaa002200220022,0x888888aa88aa88aa,0xccc0cc00cc00cc00,0x8888c8c8c8c8c8c8,0x7f007f007f007f00,0x7a7a7a7a7a7a7a7a,0xf8f8f8f800000000,0xf7f70000f7f70000,0x8a0a8a0a8a0a8a0a,0xf8f8f8f8f0f0f0f0,0x8f8f8f8f88888888,0x303030303030,0xfff00000ff000000,0xaaaaeeeeeeeeeeee,0xccccc0c0c0c0c0c0,0xffddffdd00000000,0xdddd000000000000,0x4040f0f04040f0f0,0xffbbff00ffbbff00,0xf4f44444f4f44444,0xa0a0000000000000,0xfefeccccfefecccc,0x3232000032320000,0xaa88aa8888888888,0xa0affff00000000,0xd0d0d0d0f0f0f0f0,0x7777555533330000,0xff33000000000000,0x7070505070705050,0xafaf000000000000,0xffff00aa00aa00aa,0xcc88cc00cc88cc00,0xbaba303030303030,0xcfcfffff00000000,0xffccffff00000000,0xaaa00000aaa00000,0x50505050f0f0f0f0,0xaa80aa8000000000,0xaa2aaa2aaa2aaa2a,0xff3fff3f00000000,0x3f3fffff00000000,0xbabababa30303030,0xff30ff3000000000,0xff33ffff00000000,0xffbbffbbaaaaaaaa,0xeaeaeaea00000000,0xbbaabbaabbaabbaa,0xf3c0f3c0f3c0f3c0,0xaaaa020202020202,0xf3f3000000000000,0x8a8a00008a8a0000,0x7575000075750000,0xaabb0000aabb0000,0xaabbaabb00000000,0xaaa0aaa000000000,0xc000ccccccccc,0xffffffccffccffcc,0xffccffccffcc,0xfff3fff3f0f0f0f0,0x5550550055505500,0x8800aa008800aa,0xccc0cc0000000000,0xf000f0fff0fff0,0xc8c88888c8c88888,0x88008888888888,0xff33ff00ff00ff00,0x5555550055005500,0xf0ff0f0f0f0f0f0,0x2222aaaaaaaaaaaa,0xf00ff00ff00ff00,0x44cc44cc44cc44cc,0xa000a000a000a0,0xff0f0000ff0f0000,0xff0fff00ff0fff00,0xcfcfcfcfcccccccc,0xff0fff0fff00ff00,0x2020202020202020,0x4c4c4c4c4c4c4c4c,0xcc00cc00000000,0x3322332233223322,0x88cc88cc88cc88cc,0xc0c0c0ccccccccc,0xddddccccddddcccc,0xff55ff00ff55ff00,0xc000c000c000c0,0x30003000300030,0xffccff00ffccff00,0xfcf0fcf0fcf0fcf0,0xcfc0cfc0cfc0cfc,0xc000c000c000c,0xc0c00000c0c0000,0xc0c0c0c000000000,0xc0c0c0c00000000,0xf0000000f0000,0xf0ff0000f0ff0000,0xf000f0f0f000f0f0,0xf0f03030f0f03030,0xcccc0000cccc,0x333cffccfffcffcc,0xfffaffaa888a88aa,0x504ffccffccffcc,0xaccceccceccce,0x8880aaa0aaa0aaa0,0x5550777077707770,0xfff0ffc0c0c0c0c0,0xfff5ff00ff55ff00,0x3330330033003300,0xccccffccffccffcc,0xa00aa888a88aa,0xff80ff8080808080,0xff70ff7000000000,0x7770000077700000,0xff77ff0000000000,0x8880fff08880fff0,0xffff777700000000,0xf7f7777700000000,0xfff8888888888888,0x8008888888888,0xffbbff00ff00ff00,0xbbbbbb00bb00bb00,0xc8c8fafa0000fafa,0xff37ff3700000000,0xc8c8c8c8c8c8,0xc8c8000000000000,0xfafafa00fa00fa00,0xa0afafafafafafa,0xfafa0a0a0a0a0a0a,0xffff000a000a000a,0xf8f8f0f0fafafafa,0x3f2a3f2a00000000,0xcc88ffaa00000000,0x3f3b3f3b00000000,0x3f373f3700000000,0xffd5ffd5c0c0c0c0,0x37373f3f00000000,0x4400cccccccccc,0xccc0fff00000fff0,0x3b3b3f3f00000000,0x2a2a3f3f00000000,0xaa88ffcc00000000,0x55505500fff0ff00,0x300030f0f0f0f0,0xc8c8c8c8cccccccc,0x3f303f3000000000,0xfffcfffcfffc,0xff8aff8a00000000,0xff75ff7500000000,0xfcf0fcf0f0f0f0f0,0xaa88ffccffccffcc,0xaaaaaa88aa88aa88,0x8880aaa08880aaa0,0x222a000aaaaaaaaa,0x888a888a000a000a,0xf8f88888fafaaaaa,0xffffccc0ccc0ccc0,0x3333333033303330,0x3330000000000000,0x3030f0f0f0f0f0f0,0x888aaaaaaaaaaaaa,0xfff0ccc0ccc0ccc0,0x444c44cccccccccc,0xccc4cc4444444444,0x222a22aaaaaaaaaa,0xaaa2aa2222222222,0xccc00000c0c00000,0xff44ffccffccffcc,0xff50fff0fff0fff0,0xff88ffccffccffcc,0xaa88aa00aa00aa00,0xffaaff88ff88ff88,0x8800aa00aa00aa,0xaa000a000a000a,0xfff0ffc0ffc0ffc0,0x7777f7f700000000,0x7f7f00007f7f0000,0x707ffff00000000,0xf8f80000f8f8f8f8,0xf8f0f8f0f8f0f8f0,0x7788778877887788,0xf070f070f070f070,0x80f080f080f080f0,0xf8f80000f0f00000,0xf8f80000ffff0000,0xbbbb8888bbbb8888,0x6666666600000000,0xafa0afa0afa0afa,0x3b0a3b0a3b0a3b0a,0xff0aff0a0a0a0a0a,0x7722772277227722,0x30ba30ba30ba30ba,0xc0c0c0c0c0c0,0x8b8b8b8b00000000,0xff30ff3030303030,0x88bb000088bb0000,0xeafaeafaeafaeafa,0xfffff00000000,0xfff00000fff0fff0,0x88f8000088f80000,0xaa0aaa0aaaaaaaaa,0x808888808088888,0xf8f8000088880000,0x7770777077007700,0xaa0a0a0aaa0a0a0a,0xaafaaafafafafafa,0xcccceeeeeeeeeeee,0x3333303030303030,0xff11ff1100000000,0xdfdfdfdf00000000,0xff22ff2200000000,0xddd0ddd000000000,0xff22ff2222222222,0xddd0ddd0ddd0ddd0,0xd0d0f0f0f0f0f0f0,0xff22ff00ff00ff00,0xff44ff4400000000,0xcc80cc80cc80cc80,0xffa0ffa000000000,0xff5fff5f00000000,0x5f5fffff00000000,0x5a5a5a5a5a5a5a5a,0xffa0ff00ff00ff00,0xc8ff0000c8ff0000,0xc800c800c800c8,0x3030303000000000,0xfbfb333300000000,0xcdcdffffcccccccc,0xc8c80000cccccccc,0xfff50000fff50000,0xc4c4ccccc4c4cccc,0xf5f5ffff00000000,0x808cccc0808cccc,0x8888cccc00000000,0x7777333355550000,0x8888cccc0000cccc,0x88880000cccc0000,0xf5c4f5c4f5c4f5c4,0xbbbb0000aaaa0000,0x808cccccccccccc,0xff50ff5000000000,0x3f2a3f2a3f2a3f2a,0xcf8acf8acf8acf8a,0xcc88ffaacc88ffaa,0xc0c4c0c4c0c4c0c4,0xf0affaa0f0affaa,0xffaa332233223322,0xc0c8c0c8c0c8c0c8,0xcc44cccccc44cccc,0xff55ffff00000000,0xffddffddcccccccc,0xaa00aa00aa,0xcc44cccccccccccc,0x5454fcfcfcfcfcfc,0xddddffffcccccccc,0xeaeac0c0eaeac0c0,0x5454fcfc5454fcfc,0xbaba3030baba3030,0x5544ffcc5544ffcc,0xb0b0a0a0b0b0a0a,0x3f3f0f0f00000000,0x3f3f0f0f33330000,0xfcfccccc00000000,0xc4c4c0c0c4c4c0c0,0xff55ff0000000000,0xd5d5c0c0d5d5c0c0,0x7575303075753030,0xaa88ffccaa88ffcc,0xcececececccccccc,0xc8c8c8c8c0c0c0c0,0xeaeaeaeac0c0c0c0,0xaa8aaa8a00000000,0x8a8aaaaa00000000,0xdddd555500000000,0x8a8a0a0a00000000,0x5540554055405540,0x1515151500000000,0x3f003f00000000,0x3f0c3f0c3f0c3f0c,0x82a082a082a082a,0xc0c0000000000000,0xaaaa808080808080,0xaaaa2a2a2a2a2a2a,0xfffc000000000000,0xff03ff0300000000,0xffff030300000000,0xfcfcffff00000000,0xff0cff0c00000000,0xfff3000000000000,0xf3f3ffff00000000,0x808aaaa0808aaaa,0x808aaaaaaaaaaaa,0xc0cffff00000000,0xff0cff0c0c0c0c0c,0xaaaa080808080808,0x8a008a8a8a8a8a,0x75750000ffff0000,0xffcfffcf00000000,0xaaaa202020202020,0x8a8aaaaaaaaaaaaa,0xaaaa8a8a8a8a8a8a,0xfcf00000fcf00000,0xcc00ccffccffcc,0xaa88aaaaaa88aaaa,0x5544554400000000,0x88aaaaaaaaaaaa,0xc000c0f0f0f0f0,0xaaaa008800880088,0xccf0ccf0ccf0ccf0,0xaa88aa00aa88aa00,0xffccff0000000000,0xbbbbaaaa00000000,0x8080a0a08080a0a0,0x8080a0a0a0a0a0a,0x4444555500000000,0x80808080a0a0a0a0,0x7770777055505550,0xddd5ddd500000000,0x8880aaaa8880aaaa,0x88808880aaaaaaaa,0x333f0000ffff0000,0xfffffff0fff0fff0,0xcccfcccccccfcccc,0xfff0555055505550,0xccc0cccccccccccc,0x44c444c444c444c4,0xff0fffff00000000,0xaaaaaa0aaa0aaa0a,0xf000f000f0,0xfafaaaaa00000000,0xc4c44444c4c44444,0xa8a88888a8a88888,0x8a8a88888a8a8888,0x2a2a22222a2a2222,0xff0fff0000000000,0x3f003f0033003300,0x88c888c8c8c8c8c8,0xff00aa00aa00aa,0xff55ff00ff00ff00,0xffccff00ff00ff00,0xff00ffccffccffcc,0xff0fff00ff00ff00,0xf0f0f000f000f00,0x5555aaaaaaaaaaaa,0xaaaacccccccccccc,0xa0a020202020202,0xff00cc00cc00cc,0xccccfcfcfcfcfcfc,0xf0f0f000f000f000,0xf000f0f0f0f0f0f0,0x8a8a0a0a0a0a0a0a,0x5555444444444444,0xbbbbaaaaaaaaaaaa,0xfafaaaaaaaaaaaaa,0x4444c4c4c4c4c4c4,0xff88ff00ff88ff00,0xf500f500f500f500,0xeecceecceecceecc,0x7744774477447744,0xbb88bb88bb88bb88,0xf888f888f888f888,0xaafaaafaaafaaafa,0xf000f000000000,0x8f888f888f888f88,0xa0aaa0aaa0aaa0aa,0xcfcccfcccfcccfcc,0xf8f8f8f888888888,0xfafafafaaaaaaaaa,0xf0f0000ffff0000,0xe0e0e0e0e0e0e0e0,0xeeee000000000000,0xeeeeeeeeeeee,0x202020202020202,0x2222000000000000,0xecececececececec,0x5f5f00005f5f0000,0xcdcdcdcd00000000,0xcececece00000000,0xc4c4c4c400000000,0xf5f50000ffff0000,0x4444000044440000,0xbbbbbbbbaaaaaaaa,0xdcdcdcdcdcdcdcdc,0xffff505050505050,0x8c0c8c0c8c0c8c0c,0xf0a0f0a0f0a0f0a0,0xffaaffaaffaa,0xff55000000000000,0xaa000000000000,0xddccddccddccddcc,0xf5f0f5f0f5f0f5f0,0xeeeecccc00000000,0xfafaf0f000000000,0x8c8c0c0c8c8c0c0c,0xafaf0f0f00000000,0xa8a80000a8a80000,0xa0a0f0f0a0a0f0f0,0xaa22aa2200000000,0xa0aaaaa00000000,0x2a2a2a2aaaaaaaaa,0xfff0f0f0fff0f0f0,0xfc30fc30fc30fc30,0xfc00fc00fc00fc00,0xfcfc0000fcfc,0x303000003030000,0xcfcf000000000000,0xffcc000000000000,0xfcfcf0f0fcfcf0f0,0xeeeeeeeeaaaaaaaa,0xaa88aa88aa00aa00,0xfcccfcccfcccfccc,0x333f333f00000000,0xf0000ffff0000,0xccc0ccc0cccccccc,0xccfc0000ccfc0000,0xff0f000000000000,0xffff00f000f000f0,0xcccccc00cccccc,0xa0a0aaaaa0a0aaaa,0xfcfc0000cccc0000,0xaa00aaaaaaaaaaaa,0xcc0ccc0c0c0c0c0c,0xf5f5f0f0f0f0f0f0,0xaaaaa0a0a0a0a0a0,0xcccc0c0c0c0c0c0c,0xcccccc00cc00cc00,0xfcfcfcfccccccccc,0xfa00fa00fa00fa00,0xf000ff00f000ff00,0x1050105010501050,0x1010505010105050,0xffcc0000ffcc,0xff00cc00ff00cc00,0xff00cc00ff00cc,0xf0f0f000f0f0f000,0xf0f000f0f0f000f0,0xffffccccffffcccc,0xf0f00000f0f0,0xa88aa888a88aa,0xfff0707070707070,0xfffcffcccccccccc,0xf0faf0faf0,0x8ffccaa88ffcc,0x554cffccffccffcc,0x330cffccffccffcc,0xc0f0c0f0c0f0,0x333c33ccfffcffcc,0x8aaaa8888aaaa,0xfff0330033303300,0x8787878700000000,0x7777cccc4444cccc,0x87878787f0f0f0f0,0x88888800ff00ff00,0x88bf000088bf0000,0x77000000000000,0x7777888888888888,0xfff2222222222222,0xff00ffc8ffc8ffc8,0x3636cccc3636cccc,0x400cccccccccc,0x8cccccccccccc,0x7a7a7a7a5a5a5a5a,0xaa0088cccccccc,0x888c00cc888c00cc,0x6666eeeecccccccc,0xaaaa0a0a2a2a0a0a,0xaabf0000003f0000,0x77705550fff0fff0,0xaabf000000000000,0xfff0303030303030,0xffc0ffc033003300,0x5555ffccffccffcc,0x78785a5a78785a5a,0x8880aaa0fff0fff0,0x333b000abbbbaaaa,0x222a000aaaaa000a,0x787878785a5a5a5a,0x222a0000aaaaaaaa,0x3330fff0fff0fff0,0xcccc000c000c000c,0xffc4ffc4ff44ff44,0xfffdccccddddcccc,0xfff0f0f0f0f0,0xaaa8888888888888,0xff0cffccffccffcc,0xff00330033003300,0xfff0000033300000,0xfff0ff0033303300,0x888aaaaa8a8aaaaa,0xff80ffc0ffc0ffc0,0x7f7f3f3f00000000,0xff88ffcc00000000,0xff77ff3300000000,0x8888222222222222,0xffaaff8800000000,0xff55ffdd00000000,0xffaaff0a00000000,0xff55fff500000000,0x7777775500000000,0x202aaaa0202aaaa,0xff70ff00ff70ff00,0xfa72fa72fa72fa72,0x88fa88fa88fa88fa,0x77aa77aa77aa77aa,0xff70ff70fff0fff0,0x74747474fcfcfcfc,0x9999999900000000,0xd8d8f8f8d8d8f8f8,0x7740774077407740,0x888f0000888f0000,0xf8f8888800000000,0x8880880088808800,0xbbbb888888888888,0x808888888888888,0x8888808080808080,0x7777707070707070,0x8888880088008800,0xfdfd000000000000,0xffff020202020202,0xffd0ffd0d0d0d0d0,0xf2f2f0f0f0f0f0f0,0xffb0ff00ffb0ff00,0x4f00ff004f00ff00,0xbfbf0f0f00000000,0x40f0f0f040f0f0f0,0x4040f0f0f0f0f0f0,0xccccffffcccccccc,0xf4f4444444444444,0x4444f4f4f4f4f4f4,0x8888000088888888,0xd8d8fafad8d8fafa,0x3a3a3a3a00000000,0xcacacaca00000000,0x37370000ffff0000,0xc8c80000ffff0000,0xfac8fac800000000,0xc800c8fafafafa,0xc8fa0000c8fa0000,0xfbfa3300fbfa3300,0xc8c80000fafafafa,0xc8c8fafa00000000,0x3737050500000000,0x3737000005050000,0xfefecccc00000000,0xcdcdffff00000000,0xccc8cc00ccc8cc00,0x3332330033323300,0xcdccffcccdccffcc,0xc8cc00ccc8cc00cc,0xfac8fac8c8c8c8c8,0xc8c80000c8c8c8c8,0x3232000032323232,0x3b3b000000000000,0x3b3bffff00000000,0xffc4ffc4c4c4c4c4,0xccc4ccc400000000,0x3b3b333300000000,0xf7f7333300000000,0x3b3b0a0a33330000,0x3b3b0a0a00000000,0xc4c4cccccccccccc,0xf5f5c4c4c4c4c4c4,0xa0acececececece,0x3b3b0a0a0a0a0a0a,0xf5f5f500f500f500,0xff73ff7350505050,0x3230000032300000,0xdcfc0000dcfc0000,0xcf8acf8a00000000,0xcc88ffff00000000,0xcc88ffaa0000ffaa,0xffaacc88cc88cc88,0xcc88ffaaffaaffaa,0xf0affaaffaaffaa,0xffaa0f0a0f0a0f0a,0x44cccccccccccc,0xff75ff7530303030,0xff77ff5533330000,0xffffff5500000000,0x88cccccccccccc,0x6666cccc6666cccc,0xd8d8f0f0d8d8f0f0,0xffffcccc4444cccc,0x5a5af0f05a5af0f0,0xc8c8f0f0c8c8f0f0,0xc8c8c0c0fafaf0f0,0xdddd0000cccc0000,0x7777ffff33330000,0xeaeac0c000000000,0xabab030300000000,0xbaba303000000000,0xaabb003300000000,0xaaaf000f00000000,0x5550ff005550ff00,0x5555cccc4444cccc,0xaaaacccceeeecccc,0x5555f0f05050f0f0,0x8a8acfcf00000000,0xff77ff3355550000,0xaaaacccc8888cccc,0x5555ccccddddcccc,0x5555f0f0f5f5f0f0,0xff80ff80ff00ff00,0x4040f0f0c0c0f0f0,0xffbbff00ff33ff00,0xc8c8fafac0c0f0f0,0xd5d5c0c0ffffc0c0,0x75753030ffff3030,0xaa88ffcc0000ffcc,0x55405540ffc0ffc0,0xaa2aaa2a00000000,0x2a2aaaaa00000000,0xaabb000000330000,0xaa88aaaa00000000,0xaa88aa0000000000,0x2a2a0a0a00000000,0xc4c44444cccccccc,0xa8a8888800000000,0x8a8a888800000000,0x2a2a222200000000,0x2a2affff00000000,0xaabf0000aabf0000,0xaabfaabf00000000,0xffc0000000000000,0x2a2aaaaa0000aaaa,0x2828282828282828,0xaa80aa8080808080,0xd5d5c0c0c0c0c0c0,0x2a2aaaaaaaaaaaaa,0xffc0ff00ff00ff00,0xff00ffc0ffc0ffc0,0xfdfd000055550000,0x330c330c330c330c,0xffff000c000c000c,0xf7f7555500000000,0x8aff00008aff0000,0x7575000000000000,0x8a008aaaaaaaaa,0xbaba0000ffff0000,0x8a8aaaaa0000aaaa,0xcfc0cfc000000000,0xff30ff00ff00ff00,0x7575303030303030,0xaa88ffff00000000,0xaabb0000ffff0000,0xaa88aaaa0000aaaa,0xaa88aaaaaaaaaaaa,0x880000aaaaaaaa,0xffbb0000aaaa0000,0xff77000055550000,0xfff30000f0f00000,0xaaaaaa22aa22aa22,0xf8fa0000f8fa0000,0xeafa0000eafa0000,0x2a2aaaaa2222aaaa,0xf7f7f5f500000000,0xf7f7f5f5f0f0f0f0,0x7770555077705550,0x8800aaaaaaaaaa,0x2a2a0a0a22220000,0x66666666aaaaaaaa,0xddd0ddd055505550,0x3c3c3c3cf0f0f0f0,0x8888888808080808,0xccfc000000f00000,0xff80ff80ffa0ffa0,0xf7f70000f5f50000,0x88808880aaa0aaa0,0x777f0000777f0000,0x333f000000000000,0xcccfffff00000000,0xccc0cccc00000000,0x33003300ff00ff00,0xfffc0000cccc0000,0xccc0cccc0000cccc,0xccccccc0ccc0ccc0,0xcccfcccccccccccc,0xbb3bbb3b00000000,0xccfc000000000000,0xccfcccfcccfc,0xaa2aaa2a22222222,0xaa0aaaaaaaaaaaaa,0x3b3bbbbb00000000,0x8088888aaaaaaaa,0x888c88cc888c88cc,0xaaaf0000aaaf0000,0xaaafaaff00000000,0xbbbabbaabbbabbaa,0xcccf0000cccf0000,0x2a2aaaaa22222222,0x808aaaa8888aaaa,0x888a888a8a8a8a8a,0x3330000030300000,0x2232223232323232,0xaafa0000fafa0000,0xccfc0000fcfc0000,0xff0000ff00ff00,0xaaaa00000a0a0000,0x55550000f5f50000,0xc8c8c0c0c0c0c0c0,0xcc88cc00cc00cc00,0x5555f0f0f0f0f0f0,0x8080c0c0c0c0c0c0,0x7070303030303030,0x8800cc00cc00cc,0xc4c4c0c0c0c0c0c0,0xa0a2a2a2a2a2a2a,0xa0a8a8a8a8a8a8a,0x2a2a0a0a0a0a0a0a,0xc4c4444444444444,0xa8a8888888888888,0x5550550055005500,0x88888a8a8a8a8a8a,0xffaaff0aff0aff0a,0x8888a8a8a8a8a8a8,0x8a8a888888888888,0x2a2a222222222222,0x444444cc44cc44cc,0xa0a0aaa0aaa0aaa,0x88aa888888888888,0x22aa222222222222,0xaaa0a0a0a0a0a0a,0xf800f800f800f8,0xff08ff08ff08ff08,0x70007000700070,0x7070000070700000,0x8f8f00008f8f0000,0xf080f080f080f080,0xff880000ff880000,0x77000000770000,0xff770000ff770000,0xf7f7f0f0f7f7f0f0,0x7272727272727272,0x888088808880888,0x8808880888088808,0x8088808880888088,0x8f8f88888f8f8888,0x808080888888888,0x8080808088888888,0xff888888ff888888,0x2e2e2e2e2e2e2e2e,0x22ee22ee22ee22ee,0xee22ee22ee22ee22,0xf1f10000f1f10000,0xf1f1f1f100000000,0xeee0eee0eee0eee,0xee0eee0eee0eee0e,0xe0eeeee0e0eeeee,0xe0e0e0eeeeeeeee,0xee00eeeeeeeeee,0xf2f20000f2f20000,0xf2f2f2f200000000,0xfdfd0000fdfd0000,0xfdfdfdfd00000000,0x2f2f2f2f00000000,0x22220000ffff0000,0xf222f222f222f222,0x22f222f222f222f2,0x2f222f222f222f22,0xf2f22222f2f22222,0xf2f2f2f222222222,0x2f2f2f2f22222222,0x222222222222,0xf4f40000f4f40000,0xf4f4f4f400000000,0xb0b00000b0b00000,0xbb000000bb000000,0xbb000000bb0000,0x4400ff004400ff00,0x44ee44ee44ee44ee,0xf444f444f444f444,0x44f444f444f444f4,0xf4f4f4f444444444,0xff44ff4444444444,0xecececec00000000,0xb3b30000b3b30000,0xb3b3b3b300000000,0xcc4ccc4ccc4ccc4c,0x4c4ccccc4c4ccccc,0x4c4c4c4ccccccccc,0x80808080cccccccc,0xa0a00000ffff0000,0xffffa0a0a0a0a0a0,0xa0a0a0a0a0a0,0x5f5f000000000000,0xc800c800c800c800,0xff32ff32ff32ff32,0xcd00cd00cd00cd00,0x32fa32fa32fa32fa,0xfa32fa32fa32fa32,0x32323232fafafafa,0xcc04cc04cc04cc04,0xfa000000fa000000,0xfa000000fa0000,0xc4c40000c4c40000,0x3b3b00003b3b0000,0xcc08cc08cc08cc08,0x8080808cccccccc,0xa0a0000ffff0000,0xce0ace0ace0ace0a,0xace0ace0ace0ace,0xcececece0a0a0a0a,0xa0a000000000000,0xa0a0a0a0a0a,0xdcdcdcdc00000000,0x8c8c00008c8c0000,0x7373000073730000,0x8c8c8c8c00000000,0x7373737300000000,0xcc40cc40cc40cc40,0xdc50dc50dc50dc50,0xaf8caf8caf8caf8c,0x50dc50dc50dc50dc,0x7350735073507350,0x7373505073735050,0xdcdcdcdc50505050,0x7373737350505050,0xff50ff5050505050,0xdcfcdcfcdcfcdcfc,0xeac0eac0eac0eac0,0x54fc54fc54fc54fc,0xae0cae0cae0cae0c,0xba30ba30ba30ba30,0xcc880000cc880000,0x3377000033770000,0xcc88cc8800000000,0x3377337700000000,0xccddccdd00000000,0x33223322ffaaffaa,0xcc88cc88ffaaffaa,0xf0f50000f0f50000,0xf0f5f0f500000000,0xf0a0f0affaaffaa,0xcceeccee00000000,0xcc440000cc440000,0x33bb000033bb0000,0xcc44cc4400000000,0x33bb33bb00000000,0xf0fa0000f0fa0000,0xf0faf0fa00000000,0xc8c0c8c0c8c0c8c,0xfaf0faf00000000,0xcc44cc44cccccccc,0xaa0000ffff0000,0xc0eac0eac0eac0ea,0xfc54fc54fc54fc54,0xcae0cae0cae0cae,0x33bb00aa33bb00aa,0xcceeccee00aa00aa,0x33bb33bb00aa00aa,0xf0fa00aaf0fa00aa,0xf0faf0fa00aa00aa,0xfaf0faf00aa00aa,0xc4c0c4c0c4c0c4c0,0xd5c0d5c0d5c0d5c0,0x7530753075307530,0x4444cccc00000000,0x2a2a00002a2a0000,0xaeae0c0caeae0c0c,0xa2a20000a2a20000,0xaa880000aa880000,0xaaee00ccaaee00cc,0xaa220000aa220000,0xeeeeccccaaaa0000,0x22220000aaaa0000,0xbbbb3333aaaa0000,0xaafa00f0aafa00f0,0xaa0a0000aa0a0000,0xfafaf0f0aaaa0000,0xa0a0000aaaa0000,0xafaf0f0faaaa0000,0xa0a00000aaaa0000,0xddddcccc00000000,0x7070303070703030,0xff88ffccff88ffcc,0xf5f5f0f000000000,0xcc44cc00cc44cc00,0x55dd00cc55dd00cc,0xddddcccc55550000,0x55f500f055f500f0,0xf5f5f0f055550000,0x8080808000000000,0x88008800000000,0x2020202000000000,0xff22ff22ff00ff00,0x22002200000000,0xdddd0000ffff0000,0x8c8c8c8c0c0c0c0c,0xcc88cc88cc00cc00,0xa8a8a8a800000000,0xa2a2a2a200000000,0x55445544ffccffcc,0x2222aaaa00000000,0xbbbbaaaa33330000,0xaa0aaa0a00000000,0x7070707030303030,0xc4c4c4c4c0c0c0c0,0xf5f50000f0f00000,0xcc44cc44cc00cc00,0x4444cccc0000cccc,0xd5d5d5d5c0c0c0c0,0x7575757530303030,0xaa88aa88ffccffcc,0x55dd55dd00cc00cc,0x55f555f500f000f0,0xf5f55555f0f00000,0xd5d50000d5d50000,0xd5d5d5d500000000,0x80808080aaaaaaaa,0xc0c00000ffff0000,0xcfc0cfc0cfc0cfc0,0x30fc30fc30fc30fc,0xfc0cfc0cfc0cfc0c,0xfffc0000fffc0000,0xaa02aa02aa02aa02,0xfc000000fc000000,0xfc000000fc0000,0x303ffff00000000,0x2020202aaaaaaaa,0xfcfc00000000,0x3030000ffff0000,0xfcfc0000ffff0000,0xfc00fcfcfcfcfc,0xfffffcfcfcfcfcfc,0x303000000000000,0xfcfc0000fcfcfcfc,0xaa08aa08aa08aa08,0xfff30000fff30000,0xf3f30000ffff0000,0x8080808aaaaaaaa,0xc0c0000ffff0000,0xc0c000000000000,0xc0c0c0c0c0c,0x8a008a008a008a00,0x7500750075007500,0xaa20aa20aa20aa20,0x20202020aaaaaaaa,0x4545454500000000,0x30300000ffff0000,0x3030000000000000,0x5577000055770000,0x5577557700000000,0xf0ccf0ccf0ccf0cc,0xf3f0f3f00000000,0xf0f30000f0f30000,0xf0f3f0f300000000,0xf0cffcc0f0cffcc,0xf0c0f0cffccffcc,0xf0c0f0c0ffccffcc,0x220022aaaaaaaa,0x330000ffff0000,0xaa88aa88aaaaaaaa,0x33000000000000,0x55dd000055dd0000,0x55dd55dd00000000,0xf0fc0000f0fc0000,0xf0fcf0fc00000000,0xfcf0fcf00000000,0xaa22aaaaaa22aaaa,0xaa22aa22aaaaaaaa,0xcc0000ffff0000,0xf0fc00ccf0fc00cc,0xf0fcf0fc00cc00cc,0xfcf0fcf00cc00cc,0xcc000000000000,0xcc00cc00cc,0x80a080a080a080a0,0xf8faf8faf8faf8fa,0x80a080a080a080a,0x7050705070507050,0xf4f4f0f0f4f4f0f0,0xbbbbffff00000000,0xfcfcf0f000000000,0xcfcf0f0f00000000,0xcc0c0000cc0c0000,0xc0c0000cccc0000,0xc0c00000cccc0000,0xff88ffaaff88ffaa,0xf3f3f0f000000000,0xaa22aa00aa22aa00,0x22220000aaaaaaaa,0x33f300f033f300f0,0xf3f3f0f033330000,0xdddd000055550000,0xf4f4f4f4f0f0f0f0,0xff44ff44ff00ff00,0xa8a8a8a8a0a0a0a0,0xbabababafafafafa,0xbbbbaaaaffffaaaa,0xccfcccfc00f000f0,0xcc0ccc0c00000000,0xfcfcccccf0f00000,0xc0ccccc00000000,0xb0b0b0b0a0a0a0a,0xff88ff88ffaaffaa,0x88008800aa00aa,0xf3f30000f0f00000,0xaa22aa22aa00aa00,0xccc0ccc0fff0fff0,0x33f333f300f000f0,0xf3f33333f0f00000,0xc444c444c444c444,0xa888a888a888a888,0xa222a222a222a222,0xff00ff00ff00ff0,0x3330000033300000,0xfffcfffccccccccc,0xcccfcccfcccccccc,0xfff00000ffff0000,0xf000000000000,0x88c888c888c888c8,0xaafa0000aafa0000,0x55f5000055f50000,0x55f555f500000000,0x88a888a888a888a8,0xccfcccfc00000000,0x22a222a222a222a2,0x33f3000033f30000,0x33f333f300000000,0xcc0ccccccc0ccccc,0xcc0ccc0ccccccccc,0xa000a0aaaaaaaa,0xc000c0cccccccc,0xf00000ffff0000,0xf0000000000000,0x8a888a888a888a88,0x2a222a222a222a22,0xf5f5555500000000,0xa2a22222a2a22222,0xf3f3333300000000,0xa0a00000aaaaaaaa,0xc0c00000cccccccc,0xcfcfcccc00000000,0x3f3f333300000000,0xaa0aaa00aa0aaa00,0xcc0ccc00cc0ccc00,0xa0a0000aaaaaaaa,0xc0c0000cccccccc,0xc8c8c8c888888888,0xfafa0000aaaa0000,0xc4c4c4c444444444,0xf5f5000055550000,0xa8a8a8a888888888,0xa2a2a2a222222222,0xf3f3000033330000,0xaaa0aaa0aa00aa00,0xccc0ccc0cc00cc00,0x8a8a8a8a88888888,0x3f3f000033330000,0xaa0aaa0aaa00aa00,0xcc0ccc0ccc00cc00,0xa0aaaaa0000aaaa,0xc0ccccc0000cccc,0xcc444444cc444444,0xaa888888aa888888,0xaa222222aa222222,0xccc0c0c0ccc0c0c0,0xcc0c0c0ccc0c0c0c,0x22002222222222,0xcc44cc4444444444,0xaa22aa2222222222,0x3330333030303030,0xccfcccfcfcfcfcfc,0xcccc888888888888,0x3333222222222222,0xf0f0a0a0a0a0a0a0,0xf0f0a0a0a0a0a0a,0xf0f0fafafafafafa,0xff00ffaaffaaffaa,0xa0a0f0f0f0f0f0f0,0xfcfcf0f0f0f0f0f0,0xf0f0c0c0c0c0c0c,0xf0f0fcfcfcfcfcfc,0xf3f3f0f0f0f0f0f0,0xff00f000f000f0,0xa0a0aaaaaaaaaaaa,0xf0fff0f0f0f0f0f0,0xeeeeeeee00000000,0xdd00dd00dd00dd00,0x5f5f5f5f00000000,0xa0f0a0f0a0f0a0f0,0xeeeeeeeecccccccc,0xffaaffaaff00ff00,0xa0a0a0a0f0f0f0f0,0xff55ff55ff00ff00,0x303030300000000,0xf300f300f300f300,0x33003300000000,0xaaeeaaeeaaeeaaee,0xccc0ccc0ccc0ccc,0xf000f00000000,0xa0a0a0a0aaaaaaaa,0xffccccccffcccccc]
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
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T:Nat:=0x6e6e6e6e6e6e6e6e
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,3,7)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xf0f0f0f0f0f0f0f0,3,[0,1],false):=mkSlice (w:=4) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,5,6],[0,4,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[2,4,8,32,64]
def s1_QM:List Nat:=[1,16,0x80]
def s1_C16:=toC16 s1_t.cuts
def s1_K16:=toC16 (s1_t.kws.map mkKwM)
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 1 7 5 3 8 0x1249 0x7fff s1_PM s1_QM s1_C16 s1_K16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 11
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [7]
set_option maxHeartbeats 0 in
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T:Nat:=0xacacacacacacacac
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5,7],[0,1,4,6])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[4,8,32,0x80]
def s2_QM:List Nat:=[1,2,16,64]
def s2_C16:=toC16 s2_t.cuts
def s2_K16:=toC16 (s2_t.kws.map mkKwM)
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 0 15 4 4 16 0x1111 0xffff s2_PM s2_QM s2_C16 s2_K16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 11
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [7]
set_option maxHeartbeats 0 in
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 3 := lowSearch s2_B s2_l_2 (by decide +kernel)

def s3_T:Nat:=0x6ee26ee26ee26ee2
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xf000f000f000f000,3,[0,1],false):=mkSlice (w:=12) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_4:SliceProp true s3_R s3_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
theorem s3_s_5:SliceProp true s3_R s3_T (0xff00ff00ff00ff,3,[2,0,1],false):=mkSlice (w:=0) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf000f000f000f000,3,[0,1],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
 · exact s3_s_4
 · exact s3_s_5
def s3_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[],[[]],[1,5,6,7,9,10,11,13,14],[0,2,3,4,8,12,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s3_QM:List Nat:=[1,4,8,16,0x100,0x1000,0x8000]
def s3_C16:=toC16 s3_t.cuts
def s3_K16:=toC16 (s3_t.kws.map mkKwM)
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 6 6 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s3_PM s3_QM s3_C16 s3_K16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s3s:=Packed.states g_in4 g_bank 11
def s3h:=Packed.hints s3_code
def s3_d_4:=s3s 2 [0x4e90493920b92b]
set_option maxHeartbeats 0 in
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s3h 0 6 [0]) s3_cfg (LevelN_nil true s3_T 3) rfl rfl (by decide+kernel)
def s3_x_4:=toC16 s3_d_4
set_option maxHeartbeats 0 in
theorem s3_n_4:2=s3_d_4.length:=rfl
def s3_d_5:=s3s 8 [0xc90d921f1311f0931f,0xa42e13a2e13a3f606]
set_option maxHeartbeats 0 in
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nl:=2) (nx:=s3_x_4) (s3h 4 6 [0x4747]) s3_cfg s3_l_4 s3_n_4 rfl (by decide+kernel)
def s3_x_5:=toC16 s3_d_5
set_option maxHeartbeats 0 in
theorem s3_n_5:8=s3_d_5.length:=rfl
def s3_d_6:=s3s 1 [15]
set_option maxHeartbeats 0 in
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nl:=8) (nx:=s3_x_5) (s3h 4 6 [0]) s3_cfg s3_l_5 s3_n_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 7 := lowSearch s3_B s3_l_6 (by decide +kernel)

def s4_T:Nat:=0x6a6a6a6a6a6a6a6a
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[],[[]],[1,3,5,6],[0,2,4,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,8,32,64]
def s4_QM:List Nat:=[1,4,16,0x80]
def s4_C16:=toC16 s4_t.cuts
def s4_K16:=toC16 (s4_t.kws.map mkKwM)
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 1 15 4 4 16 0x1111 0xffff s4_PM s4_QM s4_C16 s4_K16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 11
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [7]
set_option maxHeartbeats 0 in
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 4 := lowSearch s4_B s4_l_3 (by decide +kernel)

def s5_T:Nat:=0x3e3e3e3e3e3e3e3e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[],[[]],[1,2,3,4,5],[0,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,16,32]
def s5_QM:List Nat:=[1,64,0x80]
def s5_C16:=toC16 s5_t.cuts
def s5_K16:=toC16 (s5_t.kws.map mkKwM)
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 1 7 5 3 8 0x1249 0x7fff s5_PM s5_QM s5_C16 s5_K16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 11
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [7]
set_option maxHeartbeats 0 in
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 4 := lowSearch s5_B s5_l_3 (by decide +kernel)

def s6_T:Nat:=0x3cec3cec3cec3cec
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,4,12)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s6_B s4_B s4_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_3:SliceProp true s6_R s6_T (0x5500550055005500,3,[1,2],false):=mkSlice (w:=8) s6_B s0_B s0_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0x5500550055005500,3,[1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
 · exact s6_s_3
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[],[[]],[2,3,5,6,7,10,11,12,13],[0,1,4,8,9,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[4,8,32,64,0x80,0x400,0x800,0x1000,0x2000]
def s6_QM:List Nat:=[1,2,16,0x100,0x200,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
def s6_K16:=toC16 (s6_t.kws.map mkKwM)
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 4 4 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s6_PM s6_QM s6_C16 s6_K16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in4 g_bank 11
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [15]
set_option maxHeartbeats 0 in
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s6h 0 4 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 6 := lowSearch s6_B s6_l_5 (by decide +kernel)

def s7_T:Nat:=0x8282828282828282
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[1,2],true):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],true)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[],[[]],[1,7],[0,2,3,4,5,6])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[2,0x80]
def s7_QM:List Nat:=[1,4,8,16,32,64]
def s7_C16:=toC16 s7_t.cuts
def s7_K16:=toC16 (s7_t.kws.map mkKwM)
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 1 63 2 6 64 65 0xfff s7_PM s7_QM s7_C16 s7_K16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 11
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [7]
set_option maxHeartbeats 0 in
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 4 := lowSearch s7_B s7_l_3 (by decide +kernel)

def s8_T:Nat:=0x6aca6aca6aca6aca
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3],true):=mkSlice (w:=1) s8_B s7_B s7_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3],false):=mkSlice (w:=4) s8_B s4_B s4_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s8_B s4_B s4_L (by decide+kernel)
def s8_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[2,1,3],true),(0xf0f0f0f0f0f0f0f0,4,[1,0,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[],[[]],[1,3,6,7,9,11,13,14],[0,2,4,5,8,10,12,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000]
def s8_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000,0x8000]
def s8_C16:=toC16 s8_t.cuts
def s8_K16:=toC16 (s8_t.kws.map mkKwM)
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 3 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s8_PM s8_QM s8_C16 s8_K16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 11
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 1 [15]
set_option maxHeartbeats 0 in
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 6 := lowSearch s8_B s8_l_5 (by decide +kernel)

def s9_T:Nat:=0x1e1e1e1e1e1e1e1e
def s9_R:List Nat:=[0,1,2]
def s9_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s9_B s0_B s0_L (by decide+kernel)
def s9_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s9_s_0
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[],[[]],[1,2,3,4],[0,5,6,7])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[2,4,8,16]
def s9_QM:List Nat:=[1,32,64,0x80]
def s9_C16:=toC16 s9_t.cuts
def s9_K16:=toC16 (s9_t.kws.map mkKwM)
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 1 1 15 4 4 16 0x1111 0xffff s9_PM s9_QM s9_C16 s9_K16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s9s:=Packed.states g_in3 g_bank 11
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 1 [7]
set_option maxHeartbeats 0 in
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s9h 0 1 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 4 := lowSearch s9_B s9_l_3 (by decide +kernel)

def s10_T:Nat:=0x1efa1efa1efa1efa
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s10_B s4_B s4_L (by decide+kernel)
theorem s10_s_1:SliceProp true s10_R s10_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s10_B s9_B s9_L (by decide+kernel)
theorem s10_s_2:SliceProp true s10_R s10_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s10_B s5_B s5_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s10_s_0
 · exact s10_s_1
 · exact s10_s_2
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[],[[]],[1,3,4,5,6,7,9,10,11,12],[0,2,8,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x1000]
def s10_QM:List Nat:=[1,4,0x100,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
def s10_K16:=toC16 (s10_t.kws.map mkKwM)
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 3 3 63 10 6 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16 s10_K16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 11
def s10h:=Packed.hints s10_code
def s10_d_5:=s10s 1 [15]
set_option maxHeartbeats 0 in
theorem s10_l_5:LevelN true s10_T 5 s10_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s10h 0 3 [0]) s10_cfg (LevelN_nil true s10_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 6 := lowSearch s10_B s10_l_5 (by decide +kernel)

def s11_T:Nat:=0xaaacaaacaaacaaac
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
theorem s11_s_0:SliceProp true s11_R s11_T (0xf0f0f0f0f0f0f0f,3,[0,1,3],false):=mkSlice (w:=0) s11_B s2_B s2_L (by decide+kernel)
def s11_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,3,[0,1,3],false)]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=by
 intro s hs;simp only [s11_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s11_s_0
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide+kernel)) (by decide+kernel)
def s11_PM:List Nat:=[4,8,32,0x80,0x200,0x800,0x2000,0x8000]
def s11_QM:List Nat:=[1,2,16,64,0x100,0x400,0x1000,0x4000]
def s11_C16:=toC16 s11_t.cuts
def s11_K16:=toC16 (s11_t.kws.map mkKwM)
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 1 1 0xff 8 8 0x100 0x101010101010101 0xffffffffffffffff s11_PM s11_QM s11_C16 s11_K16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 11
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [15]
set_option maxHeartbeats 0 in
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s11h 0 1 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T:Nat:=0xa8aca8aca8aca8ac
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[4,8,32,0x80,0x800,0x2000,0x8000]
def s12_QM:List Nat:=[1,2,16,64,0x100,0x200,0x400,0x1000,0x4000]
def s12_C16:=toC16 s12_t.cuts
def s12_K16:=toC16 (s12_t.kws.map mkKwM)
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0 0x1ff 7 9 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16 s12_K16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 11
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [15]
set_option maxHeartbeats 0 in
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T:Nat:=0x1efafe101efafe10
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,1,9),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x2020202020202020,3,[3,4],false):=mkSlice (w:=5) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0x5500000055000000,3,[1,2],false):=mkSlice (w:=24) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0x3030303030303030,4,[0,3,4],true):=mkSlice (w:=4) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0x5050505050505050,4,[1,3,4],true):=mkSlice (w:=4) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0x555500005555,3,[3,2,1],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0x2222222222222222,4,[3,4,2],false):=mkSlice (w:=1) s13_B s1_B s1_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0x3333333333333333,7,[2,0,3,4],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xcccccccccccccccc,6,[0,3,4,2],false):=mkSlice (w:=2) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0xcccc0000cccc0000,4,[0,2,3],false):=mkSlice (w:=18) s13_B s5_B s5_L (by decide+kernel)
theorem s13_s_14:SliceProp true s13_R s13_T (0x5555555555555555,6,[2,3,1,4],false):=mkSlice (w:=0) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_15:SliceProp true s13_R s13_T (0xff00ff00ff00ff,4,[4,2,0,1],false):=mkSlice (w:=0) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_16:SliceProp true s13_R s13_T (0xffff0000ffff,4,[3,2,0,1],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
theorem s13_s_17:SliceProp true s13_R s13_T (0x33003300330033,3,[4,2,0],false):=mkSlice (w:=0) s13_B s2_B s2_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x2020202020202020,3,[3,4],false),(0x5500000055000000,3,[1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0x5500550055005500,4,[1,2,4],false),(0x3030303030303030,4,[0,3,4],true),(0x3300330033003300,4,[0,2,4],false),(0x5050505050505050,4,[1,3,4],true),(0x555500005555,3,[3,2,1],false),(0x4040404040404040,3,[3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0x2222222222222222,4,[3,4,2],false),(0x3333333333333333,7,[2,0,3,4],false),(0xcccccccccccccccc,6,[0,3,4,2],false),(0xcccc0000cccc0000,4,[0,2,3],false),(0x5555555555555555,6,[2,3,1,4],false),(0xff00ff00ff00ff,4,[4,2,0,1],false),(0xffff0000ffff,4,[3,2,0,1],false),(0x33003300330033,3,[4,2,0],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
 · exact s13_s_16
 · exact s13_s_17
def s13_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[(0,0,2)]),(11,[(0,0,3)]),(12,[]),(11,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[])]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[],[[]],[4,9,10,11,12,13,14,15,17,19,20,21,22,23,25,26,27,28],[0,1,2,3,5,6,7,8,16,18,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[16,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def s13_QM:List Nat:=[1,2,4,8,32,64,0x80,0x100,0x10000,0x40000,0x1000000,0x20000000,0x40000000,0x80000000]
def s13_C16:=toC16 s13_t.cuts
def s13_K16:=toC16 (s13_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 20 20 0x3fff 18 14 0x4000 (ofL [0x100040010004001,0x10004001000400,0x1000400100040,0x400100040010004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s13_PM s13_QM s13_C16 s13_K16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (65542,5) else (17,5)) else (65537,4)) else (bif bt v 3 then (18,4) else (9,4))) else (bif bt v 2 then (65544,3) else (65541,3))) else (65536,1))
def s13s:=Packed.states g_in5 g_bank 11
def s13h:=Packed.hints s13_code
def s13_d_4:=s13s 1 [0xc815e7f66c]
set_option maxHeartbeats 0 in
theorem s13_l_4:LevelN true s13_T 4 s13_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s13h 0 20 [0]) s13_cfg (LevelN_nil true s13_T 3) rfl rfl (by decide+kernel)
def s13_x_4:=toC16 s13_d_4
set_option maxHeartbeats 0 in
theorem s13_n_4:1=s13_d_4.length:=rfl
def s13_d_5:=s13s 6 [0xc6015e78181a215e78,0xb27e40af26640af2e0,0x58c423e43f]
set_option maxHeartbeats 0 in
theorem s13_l_5:LevelN true s13_T 5 s13_d_5:=levelStep_fast (nl:=1) (nx:=s13_x_4) (s13h 4 20 [0x3c0143800e]) s13_cfg s13_l_4 s13_n_4 rfl (by decide+kernel)
def s13_x_5:=toC16 s13_d_5
set_option maxHeartbeats 0 in
theorem s13_n_5:6=s13_d_5.length:=rfl
def s13_d_6:=s13s 23 [0x4a5cf815e5c1815e5c,0x579743442bcba15e1,0x547e31816c606896d8,0x86885396f20bf20fde,0x26a25f3fd1fb00a72d,0xf8fd806897cd447e1a,0x623f601625f4ff17a7,0x14047ef2e3f61109e1]
set_option maxHeartbeats 0 in
theorem s13_l_6:LevelN true s13_T 6 s13_d_6:=levelStep_fast (nl:=6) (nx:=s13_x_5) (s13h 26 20 [0xa8014000c005400a2d,0xd3c0133d802e005800,0x79c0135bedf6003800,0xa0065600]) s13_cfg s13_l_5 s13_n_5 rfl (by decide+kernel)
def s13_x_6:=toC16 s13_d_6
set_option maxHeartbeats 0 in
theorem s13_n_6:23=s13_d_6.length:=rfl
def s13_d_7:=s13s 14 [0xe0fc29c7e307e15e3d,0x7e1a23f0a51f93e8ff,0x8fd80fc56c7ef07e18,0x883f0d71f87b]
set_option maxHeartbeats 0 in
theorem s13_l_7:LevelN true s13_T 7 s13_d_7:=levelStep_fast (nl:=23) (nx:=s13_x_6) (s13h 52 20 [0xff729f7003550b801c,0xb0015500186f680282,0xb5e240190016005c00,0x16002c002800d001c,0xaa6c00631b267fa698,0xd49003c0028e9a1,0x110014e007]) s13_cfg s13_l_6 s13_n_6 rfl (by decide+kernel)
def s13_x_7:=toC16 s13_d_7
set_option maxHeartbeats 0 in
theorem s13_n_7:14=s13_d_7.length:=rfl
def s13_d_8:=s13s 1 [31]
set_option maxHeartbeats 0 in
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nl:=14) (nx:=s13_x_7) (s13h 11 20 [0x7b6d3b50b801c]) s13_cfg s13_l_7 s13_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 9 := lowSearch s13_B s13_l_8 (by decide +kernel)

def s14_T:Nat:=0x8890889088908890
def s14_R:List Nat:=[0,1,2,3]
def s14_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,3,11)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
theorem s14_s_0:SliceProp true s14_R s14_T (0xff00ff00ff00ff,4,[2,0,1],false):=mkSlice (w:=0) s14_B s7_B s7_L (by decide+kernel)
theorem s14_s_1:SliceProp true s14_R s14_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s14_B s5_B s5_L (by decide+kernel)
def s14_Z:List SliceD:=[(0xff00ff00ff00ff,4,[2,0,1],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true)]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=by
 intro s hs;simp only [s14_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s14_s_0
 · exact s14_s_1
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[],[[]],[4,7,11,15],[0,1,2,3,5,6,8,9,10,12,13,14])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide+kernel)) (by decide+kernel)
def s14_PM:List Nat:=[16,0x80,0x800,0x8000]
def s14_QM:List Nat:=[1,2,4,8,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s14_C16:=toC16 s14_t.cuts
def s14_K16:=toC16 (s14_t.kws.map mkKwM)
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 2 2 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s14_PM s14_QM s14_C16 s14_K16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s14s:=Packed.states g_in4 g_bank 11
def s14h:=Packed.hints s14_code
def s14_d_3:=s14s 5 [0xd8ec8b8a48d857822c,0x11c8b9ff8]
set_option maxHeartbeats 0 in
theorem s14_l_3:LevelN true s14_T 3 s14_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s14h 0 2 [0]) s14_cfg (LevelN_nil true s14_T 2) rfl rfl (by decide+kernel)
def s14_x_3:=toC16 s14_d_3
set_option maxHeartbeats 0 in
theorem s14_n_3:5=s14_d_3.length:=rfl
def s14_d_4:=s14s 4 [0x1407df0f8578f821f]
set_option maxHeartbeats 0 in
theorem s14_l_4:LevelN true s14_T 4 s14_d_4:=levelStep_fast (nl:=5) (nx:=s14_x_3) (s14h 4 2 [13]) s14_cfg s14_l_3 s14_n_3 rfl (by decide+kernel)
def s14_x_4:=toC16 s14_d_4
set_option maxHeartbeats 0 in
theorem s14_n_4:4=s14_d_4.length:=rfl
def s14_d_5:=s14s 1 [15]
set_option maxHeartbeats 0 in
theorem s14_l_5:LevelN true s14_T 5 s14_d_5:=levelStep_fast (nl:=4) (nx:=s14_x_4) (s14h 2 2 [0]) s14_cfg s14_l_4 s14_n_4 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 6 := lowSearch s14_B s14_l_5 (by decide +kernel)

def s15_T:Nat:=0x6eee6eee6eee6eee
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,11,15),(3,7,15)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s15_B s1_B s1_L (by decide+kernel)
def s15_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s15_s_0
def s15_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14],[0,4,8,12,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,4,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000]
def s15_QM:List Nat:=[1,16,0x100,0x1000,0x8000]
def s15_C16:=toC16 s15_t.cuts
def s15_K16:=toC16 (s15_t.kws.map mkKwM)
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 1 1 31 11 5 32 0x4210842108421 0x7fffffffffffff s15_PM s15_QM s15_C16 s15_K16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s15s:=Packed.states g_in4 g_bank 11
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 1 [15]
set_option maxHeartbeats 0 in
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s15h 0 1 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 5 := lowSearch s15_B s15_l_4 (by decide +kernel)

def s16_T:Nat:=0xeefaeefaeefaeefa
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
def s16_Z:List SliceD:=[]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=fun _ h=>by cases h
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[],[[]],[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide)) (by decide+kernel)
def s16_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s16_QM:List Nat:=[1,4,0x100,0x1000]
def s16_C16:=toC16 s16_t.cuts
def s16_K16:=toC16 (s16_t.kws.map mkKwM)
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 0 0 15 12 4 16 0x111111111111 0xffffffffffff s16_PM s16_QM s16_C16 s16_K16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s16s:=Packed.states g_in4 g_bank 11
def s16h:=Packed.hints s16_code
def s16_d_3:=s16s 1 [15]
set_option maxHeartbeats 0 in
theorem s16_l_3:LevelN true s16_T 3 s16_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s16h 0 0 [0]) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T:Nat:=0x1efefeba1efefeba
def s17_R:List Nat:=[0,1,2,3,4]
def s17_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4),(3,2,10),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
theorem s17_s_0:SliceProp true s17_R s17_T (0x3300000033000000,3,[0,2],false):=mkSlice (w:=24) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_1:SliceProp true s17_R s17_T (0x4040404040404040,3,[3,4],false):=mkSlice (w:=6) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_2:SliceProp true s17_R s17_T (0x5500000055000000,3,[1,2],false):=mkSlice (w:=24) s17_B s0_B s0_L (by decide+kernel)
theorem s17_s_3:SliceProp true s17_R s17_T (0xff000000ff000000,4,[0,1,2],false):=mkSlice (w:=24) s17_B s9_B s9_L (by decide+kernel)
theorem s17_s_4:SliceProp true s17_R s17_T (0x5555000055550000,4,[1,2,3],false):=mkSlice (w:=16) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_5:SliceProp true s17_R s17_T (0x3300330033003300,4,[0,2,4],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_6:SliceProp true s17_R s17_T (0x4444444444444444,4,[3,4,2],false):=mkSlice (w:=2) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_7:SliceProp true s17_R s17_T (0x5500550055005500,4,[1,2,4],false):=mkSlice (w:=8) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_8:SliceProp true s17_R s17_T (0xc0c0c0c0c0c0c0c0,4,[0,3,4],false):=mkSlice (w:=6) s17_B s5_B s5_L (by decide+kernel)
theorem s17_s_9:SliceProp true s17_R s17_T (0xf0f0f0f0f0f0f0f0,6,[3,4,1,0],true):=mkSlice (w:=4) s17_B s14_B s14_L (by decide+kernel)
theorem s17_s_10:SliceProp true s17_R s17_T (0x3333000033330000,4,[0,2,3],false):=mkSlice (w:=16) s17_B s1_B s1_L (by decide+kernel)
theorem s17_s_11:SliceProp true s17_R s17_T (0x55005500550055,3,[4,2,1],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_12:SliceProp true s17_R s17_T (0x5555555555555555,7,[2,1,3,4],false):=mkSlice (w:=0) s17_B s3_B s3_L (by decide+kernel)
theorem s17_s_13:SliceProp true s17_R s17_T (0x3333333333333333,5,[0,2,3,4],false):=mkSlice (w:=0) s17_B s15_B s15_L (by decide+kernel)
theorem s17_s_14:SliceProp true s17_R s17_T (0x555500005555,3,[3,2,1],false):=mkSlice (w:=0) s17_B s2_B s2_L (by decide+kernel)
theorem s17_s_15:SliceProp true s17_R s17_T (0xff00ff00ff00ff,4,[0,4,2,1],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
theorem s17_s_16:SliceProp true s17_R s17_T (0xffff0000ffff,4,[0,3,2,1],false):=mkSlice (w:=0) s17_B s16_B s16_L (by decide+kernel)
def s17_Z:List SliceD:=[(0x3300000033000000,3,[0,2],false),(0x4040404040404040,3,[3,4],false),(0x5500000055000000,3,[1,2],false),(0xff000000ff000000,4,[0,1,2],false),(0x5555000055550000,4,[1,2,3],false),(0x3300330033003300,4,[0,2,4],false),(0x4444444444444444,4,[3,4,2],false),(0x5500550055005500,4,[1,2,4],false),(0xc0c0c0c0c0c0c0c0,4,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,6,[3,4,1,0],true),(0x3333000033330000,4,[0,2,3],false),(0x55005500550055,3,[4,2,1],false),(0x5555555555555555,7,[2,1,3,4],false),(0x3333333333333333,5,[0,2,3,4],false),(0x555500005555,3,[3,2,1],false),(0xff00ff00ff00ff,4,[0,4,2,1],false),(0xffff0000ffff,4,[0,3,2,1],false)]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=by
 intro s hs;simp only [s17_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s17_s_0
 · exact s17_s_1
 · exact s17_s_2
 · exact s17_s_3
 · exact s17_s_4
 · exact s17_s_5
 · exact s17_s_6
 · exact s17_s_7
 · exact s17_s_8
 · exact s17_s_9
 · exact s17_s_10
 · exact s17_s_11
 · exact s17_s_12
 · exact s17_s_13
 · exact s17_s_14
 · exact s17_s_15
 · exact s17_s_16
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[(0,1,2)]),(13,[]),(12,[(0,1,3)]),(14,[]),(12,[(0,0,2)]),(12,[(0,0,3)]),(12,[]),(15,[]),(9,[(1,0,1)]),(16,[]),(9,[(3,0,1)]),(9,[(2,0,1)])]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[],[[]],[1,3,4,5,7,9,10,11,12,13,14,15,17,18,19,20,21,22,23,25,26,27,28],[0,2,6,8,16,24,29,30,31])
set_option maxHeartbeats 0 in
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide+kernel)) (by decide+kernel)
def s17_PM:List Nat:=[2,8,16,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x100000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000,0x10000000]
def s17_QM:List Nat:=[1,4,64,0x100,0x10000,0x1000000,0x20000000,0x40000000,0x80000000]
def s17_C16:=toC16 s17_t.cuts
def s17_K16:=toC16 (s17_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 24 24 0x1ff 23 9 0x200 (ofL [0x40201008040201,0x201008040201008,0x8040201008040,0x40201]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffff]) s17_PM s17_QM s17_C16 s17_K16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65542,4) else (19,4)) else (bif bt v 3 then (15,4) else (9,4))) else (bif bt v 2 then (65541,3) else (65537,3))) else (bif bt v 1 then (65544,2) else (65536,2)))
def s17s:=Packed.states g_in5 g_bank 11
def s17h:=Packed.hints s17_code
def s17_d_5:=s17s 5 [0x78345004ac802f325e,0xfd23b040327201bcd9,0x2eb3]
set_option maxHeartbeats 0 in
theorem s17_l_5:LevelN true s17_T 5 s17_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s17h 5 24 [0x7bb002c002c]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide+kernel)
def s17_x_5:=toC16 s17_d_5
set_option maxHeartbeats 0 in
theorem s17_n_5:5=s17_d_5.length:=rfl
def s17_d_6:=s17s 33 [0xc345616cbb47e6a63f,0x2b9048fd0047cc1616,0xfde745e5de2f0d109d,0x3e0d1a45720b1d9058,0x7c6ec1913cd547e806,0xea063b5031fbd08dde,0x89a897cff47ec14149,0x4ae5d61a2573511f86,0x8588fd805897c34501,0x86b91d84427975b027,0x4047ef4a3f7a31f975,1]
set_option maxHeartbeats 0 in
theorem s17_l_6:LevelN true s17_T 6 s17_d_6:=levelStep_fast (nl:=5) (nx:=s17_x_5) (s17h 26 24 [0x3656007016002c0030,0x16001c1ec0161cb80,0x1c00151c0151c0140,0xe000a800a0b4]) s17_cfg s17_l_5 s17_n_5 rfl (by decide+kernel)
def s17_x_6:=toC16 s17_d_6
set_option maxHeartbeats 0 in
theorem s17_n_6:33=s17_d_6.length:=rfl
def s17_d_7:=s17s 18 [0xed87e13a3f583f243f,0xfde9c7ec87fe07f487,0xf783f0d11fa21fa828,0x758fc35c7ef523f603,0x883f4051f9]
set_option maxHeartbeats 0 in
theorem s17_l_7:LevelN true s17_T 7 s17_d_7:=levelStep_fast (nl:=33) (nx:=s17_x_6) (s17h 46 24 [0xf319a0038319a0030a,0xb0cff99a78bb48f99b,0xb03a00b000545b5401,0x252f48d255a900]) s17_cfg s17_l_6 s17_n_6 rfl (by decide+kernel)
def s17_x_7:=toC16 s17_d_7
set_option maxHeartbeats 0 in
theorem s17_n_7:18=s17_d_7.length:=rfl
def s17_d_8:=s17s 1 [31]
set_option maxHeartbeats 0 in
theorem s17_l_8:LevelN true s17_T 8 s17_d_8:=levelStep_fast (nl:=18) (nx:=s17_x_7) (s17h 12 24 [0x6aaa8cad]) s17_cfg s17_l_7 s17_n_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 9 := lowSearch s17_B s17_l_8 (by decide +kernel)

def s18_T:Nat:=0x9990999099909990
def s18_R:List Nat:=[0,1,2,3]
def s18_E:List (Nat×Nat×Nat):=[(0,4,5),(1,4,6),(2,0,4),(3,0,8)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xff00ff00ff00ff,4,[2,0,1],false):=mkSlice (w:=0) s18_B s7_B s7_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xff00ff00ff00ff,4,[2,0,1],false)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[],[[]],[4,7,8,11,12,15],[0,1,2,3,5,6,9,10,13,14])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[16,0x80,0x100,0x800,0x1000,0x8000]
def s18_QM:List Nat:=[1,2,4,8,32,64,0x200,0x400,0x2000,0x4000]
def s18_C16:=toC16 s18_t.cuts
def s18_K16:=toC16 (s18_t.kws.map mkKwM)
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s18_PM s18_QM s18_C16 s18_K16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in4 g_bank 11
def s18h:=Packed.hints s18_code
def s18_d_4:=s18s 1 [15]
set_option maxHeartbeats 0 in
theorem s18_l_4:LevelN true s18_T 4 s18_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 5 := lowSearch s18_B s18_l_4 (by decide +kernel)

def s19_T:Nat:=0x2e002e002e002e
def s19_R:List Nat:=[0,1,2,3]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,1,9)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
def s19_Z:List SliceD:=[]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=fun _ h=>by cases h
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[],[[]],[1,2,3,5],[0,4,6,7,8,9,10,11,12,13,14,15])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide)) (by decide+kernel)
def s19_PM:List Nat:=[2,4,8,32]
def s19_QM:List Nat:=[1,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s19_C16:=toC16 s19_t.cuts
def s19_K16:=toC16 (s19_t.kws.map mkKwM)
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 0 0 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s19_PM s19_QM s19_C16 s19_K16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in4 g_bank 11
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [15]
set_option maxHeartbeats 0 in
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s19h 0 0 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 4 := lowSearch s19_B s19_l_3 (by decide +kernel)

def s20_T:Nat:=0x8383870083838700
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,8,12),(3,0,8),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0xaa00aa00aa00aa,4,[4,1,2],false):=mkSlice (w:=1) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0xcccc0000cccc,4,[3,0,2],false):=mkSlice (w:=2) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0xaaaa0000aaaa,4,[3,1,2],false):=mkSlice (w:=1) s20_B s7_B s7_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xff000000ff000000,4,[1,2,0],true):=mkSlice (w:=24) s20_B s1_B s1_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x5555555555555555,4,[3,4,1,2],false):=mkSlice (w:=0) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,6,[4,2,1,0],true):=mkSlice (w:=8) s20_B s6_B s6_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false):=mkSlice (w:=1) s20_B s18_B s18_L (by decide+kernel)
def s20_Z:List SliceD:=[(0xaa00aa00aa00aa,4,[4,1,2],false),(0xcccc0000cccc,4,[3,0,2],false),(0xaaaa0000aaaa,4,[3,1,2],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff000000ff000000,4,[1,2,0],true),(0x5555555555555555,4,[3,4,1,2],false),(0xff00ff00ff00ff00,6,[4,2,1,0],true),(0xaaaaaaaaaaaaaaaa,5,[1,2,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
def s20_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(3,[(0,0,1)]),(3,[(2,0,1)]),(7,[])]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[],[[]],[8,9,10,15,16,17,23,24,25,31],[0,1,2,3,4,5,6,7,11,12,13,14,18,19,20,21,22,26,27,28,29,30])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[0x100,0x200,0x400,0x8000,0x10000,0x20000,0x800000,0x1000000,0x2000000,0x80000000]
def s20_QM:List Nat:=[1,2,4,8,16,32,64,0x80,0x800,0x1000,0x2000,0x4000,0x40000,0x80000,0x100000,0x200000,0x400000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000]
def s20_C16:=toC16 s20_t.cuts
def s20_K16:=toC16 (s20_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 10 10 0x3fffff 10 22 0x400000 (ofL [0x100000400001,0x4000010000040,0x100000400001000,0x40000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffffffffff]) s20_PM s20_QM s20_C16 s20_K16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65537,3)) else (65541,2)) else (bif bt v 1 then (5,2) else (2,2)))
def s20s:=Packed.states g_in5 g_bank 11
def s20h:=Packed.hints s20_code
def s20_d_6:=s20s 3 [0x10146e107e1263f]
set_option maxHeartbeats 0 in
theorem s20_l_6:LevelN true s20_T 6 s20_d_6:=levelStep_fast (nl:=0) (nx:=[]) (s20h 6 10 [0x5826]) s20_cfg (LevelN_nil true s20_T 5) rfl rfl (by decide+kernel)
def s20_x_6:=toC16 s20_d_6
set_option maxHeartbeats 0 in
theorem s20_n_6:3=s20_d_6.length:=rfl
def s20_d_7:=s20s 1 [31]
set_option maxHeartbeats 0 in
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nl:=3) (nx:=s20_x_6) (s20h 4 10 [0x1baaf]) s20_cfg s20_l_6 s20_n_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 8 := lowSearch s20_B s20_l_7 (by decide +kernel)

def s21_T:Nat:=0xeacaeacaeacaeaca
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
def s21_Z:List SliceD:=[]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=fun _ h=>by cases h
def s21_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide)) (by decide+kernel)
def s21_PM:List Nat:=[2,8,64,0x80,0x200,0x800,0x2000,0x4000,0x8000]
def s21_QM:List Nat:=[1,4,16,32,0x100,0x400,0x1000]
def s21_C16:=toC16 s21_t.cuts
def s21_K16:=toC16 (s21_t.kws.map mkKwM)
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 0 0 0x7f 9 7 0x80 0x102040810204081 0x7fffffffffffffff s21_PM s21_QM s21_C16 s21_K16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s21s:=Packed.states g_in4 g_bank 11
def s21h:=Packed.hints s21_code
def s21_d_3:=s21s 1 [15]
set_option maxHeartbeats 0 in
theorem s21_l_3:LevelN true s21_T 3 s21_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s21h 0 0 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T:Nat:=0xeaeaefc0eaeaefc0
def s22_R:List Nat:=[0,1,2,3,4]
def s22_E:List (Nat×Nat×Nat):=[(0,12,13),(1,4,6),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xffff0000ffff,4,[3,1,2,0],false):=mkSlice (w:=0) s22_B s21_B s21_L (by decide+kernel)
theorem s22_s_1:SliceProp true s22_R s22_T (0x3333333333333333,4,[0,3,4,2],false):=mkSlice (w:=0) s22_B s12_B s12_L (by decide+kernel)
theorem s22_s_2:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[2,0,3,4],false):=mkSlice (w:=2) s22_B s16_B s16_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xffff0000ffff,4,[3,1,2,0],false),(0x3333333333333333,4,[0,3,4,2],false),(0xcccccccccccccccc,4,[2,0,3,4],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s22_s_0
 · exact s22_s_1
 · exact s22_s_2
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[],[[]],[6,7,8,9,10,11,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,3,4,5,12,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[64,0x80,0x100,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s22_QM:List Nat:=[1,2,4,8,16,32,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s22_C16:=toC16 s22_t.cuts
def s22_K16:=toC16 (s22_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 3 3 0x1fff 19 13 0x2000 (ofL [0x10008004002001,0x200100080040020,0x2001000800400,0x40020010008004]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7f]) s22_PM s22_QM s22_C16 s22_K16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in5 g_bank 11
def s22h:=Packed.hints s22_code
def s22_d_5:=s22s 1 [31]
set_option maxHeartbeats 0 in
theorem s22_l_5:LevelN true s22_T 5 s22_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s22h 0 3 [0]) s22_cfg (LevelN_nil true s22_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 6 := lowSearch s22_B s22_l_5 (by decide +kernel)

def s23_T:Nat:=0x88f088f088f088f0
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s23_B s2_B s2_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s23_s_0
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[],[[]],[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s23_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s23_C16:=toC16 s23_t.cuts
def s23_K16:=toC16 (s23_t.kws.map mkKwM)
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s23_PM s23_QM s23_C16 s23_K16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s23s:=Packed.states g_in4 g_bank 11
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 1 [15]
set_option maxHeartbeats 0 in
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s23h 0 1 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T:Nat:=0xa8a8afa0a8a8afa0
def s24_R:List Nat:=[0,1,2,3,4]
def s24_E:List (Nat×Nat×Nat):=[(0,4,5),(1,17,19),(2,1,5),(3,0,8),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false):=mkSlice (w:=0) s24_B s23_B s23_L (by decide+kernel)
theorem s24_s_1:SliceProp true s24_R s24_T (0xcccc0000cccc,3,[0,3,2],false):=mkSlice (w:=2) s24_B s2_B s2_L (by decide+kernel)
theorem s24_s_2:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false):=mkSlice (w:=1) s24_B s16_B s16_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f,4,[0,1,3,4],false),(0xcccc0000cccc,3,[0,3,2],false),(0xaaaaaaaaaaaaaaaa,4,[2,1,3,4],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s24_s_0
 · exact s24_s_1
 · exact s24_s_2
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[],[[]],[5,7,8,9,10,11,13,15,19,21,23,27,29,31],[0,1,2,3,4,6,12,14,16,17,18,20,22,24,25,26,28,30])
set_option maxHeartbeats 0 in
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[32,0x80,0x100,0x200,0x400,0x800,0x2000,0x8000,0x80000,0x200000,0x800000,0x8000000,0x20000000,0x80000000]
def s24_QM:List Nat:=[1,2,4,8,16,64,0x1000,0x4000,0x10000,0x20000,0x40000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x10000000,0x40000000]
def s24_C16:=toC16 s24_t.cuts
def s24_K16:=toC16 (s24_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 3 3 0x3ffff 14 18 0x40000 (ofL [0x40001000040001,0x1000040001000,0x40001000040,0x40001000040001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfff]) s24_PM s24_QM s24_C16 s24_K16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in5 g_bank 11
def s24h:=Packed.hints s24_code
def s24_d_5:=s24s 1 [31]
set_option maxHeartbeats 0 in
theorem s24_l_5:LevelN true s24_T 5 s24_d_5:=levelStep_fast (nl:=0) (nx:=[]) (s24h 0 3 [0]) s24_cfg (LevelN_nil true s24_T 4) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 6 := lowSearch s24_B s24_l_5 (by decide +kernel)

def s25_T:Nat:=0x802a802a802a802a
def s25_R:List Nat:=[0,1,2,3]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,5,7),(2,3,7),(3,1,9)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,4,[3,1,2],true):=mkSlice (w:=1) s25_B s4_B s4_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[3,1,2],true)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s25_s_0
def s25_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[],[[]],[1,3,5,15],[0,2,4,6,7,8,9,10,11,12,13,14])
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,32,0x8000]
def s25_QM:List Nat:=[1,4,16,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s25_C16:=toC16 s25_t.cuts
def s25_K16:=toC16 (s25_t.kws.map mkKwM)
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 1 1 0xfff 4 12 0x1000 0x1001001001 0xffffffffffff s25_PM s25_QM s25_C16 s25_K16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s25s:=Packed.states g_in4 g_bank 11
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [15]
set_option maxHeartbeats 0 in
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s25h 0 1 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 5 := lowSearch s25_B s25_l_4 (by decide +kernel)

def s26_T:Nat:=0x3efe3efe3efe3efe
def s26_R:List Nat:=[0,1,2,3]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s26_B s5_B s5_L (by decide+kernel)
def s26_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s26_s_0
def s26_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000]
def s26_QM:List Nat:=[1,0x100,0x4000,0x8000]
def s26_C16:=toC16 s26_t.cuts
def s26_K16:=toC16 (s26_t.kws.map mkKwM)
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 1 1 15 12 4 16 0x111111111111 0xffffffffffff s26_PM s26_QM s26_C16 s26_K16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s26s:=Packed.states g_in4 g_bank 11
def s26h:=Packed.hints s26_code
def s26_d_4:=s26s 1 [15]
set_option maxHeartbeats 0 in
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s26h 0 1 [0]) s26_cfg (LevelN_nil true s26_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 5 := lowSearch s26_B s26_l_4 (by decide +kernel)

def s27_T:Nat:=0x800a800a800a800a
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,13,15),(2,1,5),(3,1,9)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
theorem s27_s_0:SliceProp true s27_R s27_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s27_B s7_B s7_L (by decide+kernel)
def s27_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=by
 intro s hs;simp only [s27_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s27_s_0
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[],[[]],[1,3,15],[0,2,4,5,6,7,8,9,10,11,12,13,14])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide+kernel)) (by decide+kernel)
def s27_PM:List Nat:=[2,8,0x8000]
def s27_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000]
def s27_C16:=toC16 s27_t.cuts
def s27_K16:=toC16 (s27_t.kws.map mkKwM)
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 1 1 0x1fff 3 13 0x2000 0x4002001 0x7fffffffff s27_PM s27_QM s27_C16 s27_K16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 11
def s27h:=Packed.hints s27_code
def s27_d_4:=s27s 1 [15]
set_option maxHeartbeats 0 in
theorem s27_l_4:LevelN true s27_T 4 s27_d_4:=levelStep_fast (nl:=0) (nx:=[]) (s27h 0 1 [0]) s27_cfg (LevelN_nil true s27_T 3) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 5 := lowSearch s27_B s27_l_4 (by decide +kernel)

def s28_T:Nat:=0x2e2e2e2e2e2e2e2e
def s28_R:List Nat:=[0,1,2]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
def s28_Z:List SliceD:=[]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=fun _ h=>by cases h
def s28_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[],[[]],[1,2,3,5],[0,4,6,7])
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide)) (by decide+kernel)
def s28_PM:List Nat:=[2,4,8,32]
def s28_QM:List Nat:=[1,16,64,0x80]
def s28_C16:=toC16 s28_t.cuts
def s28_K16:=toC16 (s28_t.kws.map mkKwM)
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 0 0 15 4 4 16 0x1111 0xffff s28_PM s28_QM s28_C16 s28_K16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s28s:=Packed.states g_in3 g_bank 11
def s28h:=Packed.hints s28_code
def s28_d_2:=s28s 1 [7]
set_option maxHeartbeats 0 in
theorem s28_l_2:LevelN true s28_T 2 s28_d_2:=levelStep_fast (nl:=0) (nx:=[]) (s28h 0 0 [0]) s28_cfg (LevelN_nil true s28_T 1) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 3 := lowSearch s28_B s28_l_2 (by decide +kernel)

def s29_T:Nat:=0x88b888b888b888b8
def s29_R:List Nat:=[0,1,2,3]
def s29_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s29_B s28_B s28_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s29_s_0
def s29_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s29_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s29_C16:=toC16 s29_t.cuts
def s29_K16:=toC16 (s29_t.kws.map mkKwM)
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 1 1 0x3ff 6 10 0x400 0x4010040100401 0xfffffffffffffff s29_PM s29_QM s29_C16 s29_K16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s29s:=Packed.states g_in4 g_bank 11
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 1 [15]
set_option maxHeartbeats 0 in
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nl:=0) (nx:=[]) (s29h 0 1 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 4 := lowSearch s29_B s29_l_3 (by decide +kernel)

def stop_T:Nat:=0x777affcac8cac8ca
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,36,52),(5,8,40)]
set_option maxHeartbeats 0 in
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
set_option maxHeartbeats 0 in
theorem stop_s_0:SliceProp true stop_R stop_T (0xcc000000000000,3,[0,2],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1:SliceProp true stop_R stop_T (0xc0c000000000000,3,[0,3],false):=mkSlice (w:=50) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2:SliceProp true stop_R stop_T (0xc0c0c0c00000000,4,[0,3,4],false):=mkSlice (w:=34) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3:SliceProp true stop_R stop_T (0xa000a000000000,3,[1,4],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4:SliceProp true stop_R stop_T (0xc0000000c000000,3,[0,5],false):=mkSlice (w:=26) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5:SliceProp true stop_R stop_T (0xa0000000a0000000,3,[1,5],false):=mkSlice (w:=29) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6:SliceProp true stop_R stop_T (0xa0000000a000000,3,[1,5],false):=mkSlice (w:=25) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a0,6,[3,1,5,4],false):=mkSlice (w:=5) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,4,0],false):=mkSlice (w:=36) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9:SliceProp true stop_R stop_T (0xa0a0a0a000000000,4,[3,1,4],false):=mkSlice (w:=37) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[1,4,2,3],true):=mkSlice (w:=33) stop_B s14_B s14_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11:SliceProp true stop_R stop_T (0xff000000ff000000,6,[2,5,1,0],false):=mkSlice (w:=24) stop_B s6_B s6_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12:SliceProp true stop_R stop_T (0xcccc0000cccc0000,6,[2,3,0,5],false):=mkSlice (w:=18) stop_B s10_B s10_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13:SliceProp true stop_R stop_T (0xc000c000c000c00,4,[0,5,4],false):=mkSlice (w:=10) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14:SliceProp true stop_R stop_T (0xa000a000a000a000,4,[1,5,4],false):=mkSlice (w:=13) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15:SliceProp true stop_R stop_T (0xa000a000a000a00,4,[1,5,4],false):=mkSlice (w:=9) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16:SliceProp true stop_R stop_T (0xa0a00000a0a0000,4,[3,1,5],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17:SliceProp true stop_R stop_T (0xa0000000a00000,3,[1,5],false):=mkSlice (w:=21) stop_B s0_B s0_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18:SliceProp true stop_R stop_T (0x222200002222,3,[2,3,5],true):=mkSlice (w:=1) stop_B s28_B s28_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19:SliceProp true stop_R stop_T (0xf0000000f0000000,4,[1,5,0],false):=mkSlice (w:=28) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20:SliceProp true stop_R stop_T (0x30300000303,3,[5,0,3],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21:SliceProp true stop_R stop_T (0xcc000000cc000000,4,[2,0,5],false):=mkSlice (w:=26) stop_B s5_B s5_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_22:SliceProp true stop_R stop_T (0xf0f000000000000,4,[0,3,1],false):=mkSlice (w:=48) stop_B s1_B s1_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_23:SliceProp true stop_R stop_T (0xf0f00000f0f0000,6,[0,5,3,1],false):=mkSlice (w:=16) stop_B s8_B s8_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_24:SliceProp true stop_R stop_T (0xff00ff00000000,7,[0,2,1,4],false):=mkSlice (w:=32) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_25:SliceProp true stop_R stop_T (0xffff0000ffff,6,[1,5,3,0,2],false):=mkSlice (w:=0) stop_B s22_B s22_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_26:SliceProp true stop_R stop_T (0xcccc000000000000,4,[2,3,0],false):=mkSlice (w:=50) stop_B s9_B s9_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_27:SliceProp true stop_R stop_T (0xaa000000aa0000,4,[2,1,5],true):=mkSlice (w:=17) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_28:SliceProp true stop_R stop_T (0x3333333333333333,6,[5,4,3,0,2],false):=mkSlice (w:=0) stop_B s24_B s24_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_29:SliceProp true stop_R stop_T (0xa000a000a000a0,4,[1,4,5],false):=mkSlice (w:=5) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_30:SliceProp true stop_R stop_T (0xa0a0a0a0a0a0a0a,5,[3,4,1,5],true):=mkSlice (w:=1) stop_B s27_B s27_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_31:SliceProp true stop_R stop_T (0xffff,4,[1,0,2,3],false):=mkSlice (w:=0) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_32:SliceProp true stop_R stop_T (0xcc00cc00cc00cc00,5,[2,0,5,4],false):=mkSlice (w:=10) stop_B s26_B s26_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_33:SliceProp true stop_R stop_T (0xaa00aa00000000,4,[2,1,4],true):=mkSlice (w:=33) stop_B s7_B s7_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_34:SliceProp true stop_R stop_T (0x33003300000000,3,[4,0,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_35:SliceProp true stop_R stop_T (0xff000000ff0000,7,[0,2,1,5],false):=mkSlice (w:=16) stop_B s3_B s3_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_36:SliceProp true stop_R stop_T (0x333300003333,4,[5,3,0,2],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_37:SliceProp true stop_R stop_T (0xaa00aa00aa00aa,5,[2,4,5,1],true):=mkSlice (w:=1) stop_B s25_B s25_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_38:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[0,2,4,5],false):=mkSlice (w:=2) stop_B s15_B s15_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_39:SliceProp true stop_R stop_T (0xf0000000f000000,4,[5,0,1],false):=mkSlice (w:=24) stop_B s4_B s4_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_40:SliceProp true stop_R stop_T (0xff,3,[1,0,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_41:SliceProp true stop_R stop_T (0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],true):=mkSlice (w:=1) stop_B s20_B s20_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_42:SliceProp true stop_R stop_T (0xff00000000,3,[1,0,2],false):=mkSlice (w:=32) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_43:SliceProp true stop_R stop_T (0xff00ff,3,[1,0,2],false):=mkSlice (w:=0) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_44:SliceProp true stop_R stop_T (0xf0f00000f0f,4,[0,5,3,1],false):=mkSlice (w:=0) stop_B s21_B s21_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_45:SliceProp true stop_R stop_T (0x33000000330000,3,[5,0,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_46:SliceProp true stop_R stop_T (0xaaaa0000aaaa,4,[2,3,5,1],true):=mkSlice (w:=1) stop_B s19_B s19_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_47:SliceProp true stop_R stop_T (0x3333333300000000,4,[3,4,0,2],false):=mkSlice (w:=32) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_48:SliceProp true stop_R stop_T (0x303000003030000,3,[5,0,3],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_49:SliceProp true stop_R stop_T (0x33003300330033,4,[4,5,0,2],false):=mkSlice (w:=0) stop_B s23_B s23_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_50:SliceProp true stop_R stop_T (0xffffffff00000000,9,[3,2,0,1,4],false):=mkSlice (w:=32) stop_B s17_B s17_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff0000ffff0000,9,[2,3,0,5,1],false):=mkSlice (w:=16) stop_B s13_B s13_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_52:SliceProp true stop_R stop_T (0x3333000033330000,4,[5,0,2,3],false):=mkSlice (w:=16) stop_B s11_B s11_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_53:SliceProp true stop_R stop_T (0xffff00000000,4,[3,1,0,2],false):=mkSlice (w:=32) stop_B s16_B s16_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_54:SliceProp true stop_R stop_T (0xffff0000,4,[1,0,2,3],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_s_55:SliceProp true stop_R stop_T (0xff0000,3,[1,0,2],false):=mkSlice (w:=16) stop_B s2_B s2_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xcc000000000000,3,[0,2],false),(0xc0c000000000000,3,[0,3],false),(0xc0c0c0c00000000,4,[0,3,4],false),(0xa000a000000000,3,[1,4],false),(0xc0000000c000000,3,[0,5],false),(0xa0000000a0000000,3,[1,5],false),(0xa0000000a000000,3,[1,5],false),(0xa0a0a0a0a0a0a0a0,6,[3,1,5,4],false),(0xf000f000000000,4,[1,4,0],false),(0xa0a0a0a000000000,4,[3,1,4],false),(0xaaaaaaaa00000000,6,[1,4,2,3],true),(0xff000000ff000000,6,[2,5,1,0],false),(0xcccc0000cccc0000,6,[2,3,0,5],false),(0xc000c000c000c00,4,[0,5,4],false),(0xa000a000a000a000,4,[1,5,4],false),(0xa000a000a000a00,4,[1,5,4],false),(0xa0a00000a0a0000,4,[3,1,5],true),(0xa0000000a00000,3,[1,5],false),(0x222200002222,3,[2,3,5],true),(0xf0000000f0000000,4,[1,5,0],false),(0x30300000303,3,[5,0,3],false),(0xcc000000cc000000,4,[2,0,5],false),(0xf0f000000000000,4,[0,3,1],false),(0xf0f00000f0f0000,6,[0,5,3,1],false),(0xff00ff00000000,7,[0,2,1,4],false),(0xffff0000ffff,6,[1,5,3,0,2],false),(0xcccc000000000000,4,[2,3,0],false),(0xaa000000aa0000,4,[2,1,5],true),(0x3333333333333333,6,[5,4,3,0,2],false),(0xa000a000a000a0,4,[1,4,5],false),(0xa0a0a0a0a0a0a0a,5,[3,4,1,5],true),(0xffff,4,[1,0,2,3],false),(0xcc00cc00cc00cc00,5,[2,0,5,4],false),(0xaa00aa00000000,4,[2,1,4],true),(0x33003300000000,3,[4,0,2],false),(0xff000000ff0000,7,[0,2,1,5],false),(0x333300003333,4,[5,3,0,2],false),(0xaa00aa00aa00aa,5,[2,4,5,1],true),(0xcc00cc00cc00cc,5,[0,2,4,5],false),(0xf0000000f000000,4,[5,0,1],false),(0xff,3,[1,0,2],false),(0xaaaaaaaaaaaaaaaa,8,[4,5,1,2,3],true),(0xff00000000,3,[1,0,2],false),(0xff00ff,3,[1,0,2],false),(0xf0f00000f0f,4,[0,5,3,1],false),(0x33000000330000,3,[5,0,2],false),(0xaaaa0000aaaa,4,[2,3,5,1],true),(0x3333333300000000,4,[3,4,0,2],false),(0x303000003030000,3,[5,0,3],false),(0x33003300330033,4,[4,5,0,2],false),(0xffffffff00000000,9,[3,2,0,1,4],false),(0xffff0000ffff0000,9,[2,3,0,5,1],false),(0x3333000033330000,4,[5,0,2,3],false),(0xffff00000000,4,[3,1,0,2],false),(0xffff0000,4,[1,0,2,3],false),(0xff0000,3,[1,0,2],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(18,[]),(19,[]),(20,[]),(21,[]),(22,[]),(23,[]),(24,[]),(25,[]),(26,[]),(27,[]),(28,[]),(29,[]),(30,[]),(31,[]),(24,[(0,0,2)]),(32,[]),(33,[]),(34,[]),(24,[(0,1,2)]),(35,[]),(36,[]),(37,[]),(38,[]),(39,[]),(40,[]),(41,[]),(35,[(0,0,2)]),(24,[(0,1,3)]),(42,[]),(43,[]),(41,[(2,0,2)]),(44,[]),(45,[]),(46,[]),(47,[]),(48,[]),(10,[(3,0,1)]),(24,[(0,0,3)]),(49,[]),(41,[(0,0,2)]),(35,[(0,1,2)]),(24,[(2,1,2)]),(50,[(0,2,3)]),(51,[(0,2,4)]),(10,[(0,0,1)]),(35,[(0,1,3)]),(35,[(0,0,3)]),(10,[(2,0,1)]),(50,[(3,1,2)]),(51,[(3,0,2)]),(50,[(2,1,3),(3,5,2)]),(51,[(0,2,3),(0,5,4)]),(50,[(0,2,4)]),(41,[(2,3,4)]),(51,[(0,2,4),(3,5,3)]),(10,[(1,0,1)]),(50,[(0,1,3)]),(50,[(0,2,3),(0,5,4)]),(51,[(1,0,2),(0,5,4)]),(50,[(3,1,2),(0,2,3)]),(51,[(1,0,2)]),(52,[]),(50,[(0,1,3),(3,5,2)]),(24,[(2,1,3)]),(50,[(0,2,4),(3,5,3)]),(51,[(0,2,3)]),(50,[(0,2,3),(3,5,4)]),(50,[]),(50,[(0,1,3),(1,5,0)]),(51,[]),(50,[(2,1,3)]),(51,[(3,0,2),(0,2,4)]),(50,[(3,1,3)]),(50,[(0,2,3),(2,1,3)]),(50,[(0,3,4)]),(50,[(2,2,3)]),(35,[(2,1,2)]),(50,[(0,1,4),(1,5,0)]),(50,[(0,1,4)]),(51,[(3,0,4)]),(50,[(3,3,4),(3,5,2)]),(50,[(3,1,2),(3,5,3)]),(53,[]),(51,[(0,3,4)]),(51,[(3,2,4)]),(50,[(0,1,4),(3,5,2)]),(50,[(3,3,4)]),(50,[(1,1,3)]),(51,[(3,2,3)]),(54,[]),(51,[(3,2,3),(3,5,4)]),(50,[(0,1,2)]),(51,[(0,2,4),(1,0,2)]),(55,[]),(50,[(0,2,4),(3,3,4)]),(50,[(1,1,3),(0,5,4)]),(50,[(3,1,4)]),(50,[(0,2,4),(3,1,2)]),(50,[(3,1,2),(3,5,4)]),(51,[(0,2,3),(3,5,4)]),(51,[(1,0,1)]),(50,[(0,2,4),(0,1,4),(1,6,0)]),(50,[(2,1,4),(3,5,2)]),(51,[(3,0,3)]),(50,[(2,3,4)]),(50,[(0,2,3),(0,1,3)]),(51,[(0,2,3),(3,0,2)]),(50,[(0,2,4),(1,3,4)]),(50,[(2,2,4)]),(50,[(1,3,4)]),(50,[(2,1,4)]),(50,[(1,1,4)]),(51,[(0,2,4),(1,0,1)]),(50,[(0,2,4),(2,1,4)]),(50,[(0,2,4),(0,1,4)]),(50,[(0,2,3),(1,3,4)]),(51,[(0,2,4),(0,2,3)]),(50,[(2,3,4),(3,5,2)]),(50,[(1,1,3),(2,5,4)]),(24,[(0,1,3),(3,4,2)]),(51,[(3,3,4)]),(51,[(3,2,4),(3,5,3)]),(51,[(0,2,3),(1,0,2)]),(51,[(2,2,3)]),(50,[(0,2,3),(0,5,4),(1,3,4)]),(51,[(1,2,0),(0,4,5),(3,6,3)]),(50,[(1,3,4),(0,5,2)]),(51,[(0,2,3),(1,0,1)]),(50,[(0,2,3),(2,3,4)]),(51,[(1,0,2),(0,5,3)]),(50,[(1,3,4),(0,3,4)]),(51,[(3,3,4),(3,5,2)]),(51,[(1,0,3)]),(35,[(0,1,3),(3,4,2)]),(51,[(1,2,0),(0,4,5),(1,0,1)]),(35,[(2,1,3)]),(50,[(0,1,4),(1,5,0),(2,2,6)]),(51,[(1,0,2),(1,0,1)]),(51,[(0,2,4),(3,5,3),(2,4,3)]),(51,[(3,3,4),(0,2,4)]),(51,[(1,2,3)]),(50,[(0,3,1),(1,5,0),(2,2,6)]),(50,[(0,2,3),(0,3,1),(1,6,0)]),(10,[(3,0,1),(3,4,2)]),(51,[(1,2,0),(0,2,3),(1,0,1)]),(51,[(0,2,4),(1,2,0),(1,0,1)]),(24,[(0,1,2),(3,4,3)]),(51,[(1,2,0),(0,4,5),(3,6,3),(1,0,1)]),(51,[(3,0,4),(1,0,1)])]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[],[[]],[1,3,6,7,11,14,15,17,19,22,23,27,30,31,33,35,38,39,40,41,42,43,44,45,46,47,49,51,52,53,54,56,57,58,60,61,62],[0,2,4,5,8,9,10,12,13,16,18,20,21,24,25,26,28,29,32,34,36,37,48,50,55,59,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[2,8,64,0x80,0x800,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x8000000,0x40000000,0x80000000,0x200000000,0x800000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x10000000000000,0x20000000000000,0x40000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x1000000000000000,0x2000000000000000,0x4000000000000000]
def stop_QM:List Nat:=[1,4,16,32,0x100,0x200,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x1000000,0x2000000,0x4000000,0x10000000,0x20000000,0x100000000,0x400000000,0x1000000000,0x2000000000,0x1000000000000,0x4000000000000,0x80000000000000,0x800000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
def stop_K16:=toC16 (stop_t.kws.map mkKwM)
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 167 167 0x7ffffff 37 27 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (65540,11) else (65539,11)) else (61,10)) else (bif bt v 9 then (60,10) else (59,10))) else (bif bt v 8 then (bif bt v 9 then (57,10) else (40,10)) else (69,9))) else (bif bt v 7 then (bif bt v 8 then (56,9) else (54,9)) else (bif bt v 8 then (53,9) else (50,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (48,9) else (47,9)) else (bif bt v 8 then (45,9) else (44,9))) else (bif bt v 7 then (bif bt v 8 then (41,9) else (39,9)) else (bif bt v 8 then (34,9) else (29,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (52,8) else (51,8)) else (bif bt v 7 then (49,8) else (46,8))) else (bif bt v 6 then (bif bt v 7 then (43,8) else (42,8)) else (bif bt v 7 then (36,8) else (8,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (38,7) else (37,7)) else (bif bt v 6 then (35,7) else (33,7))) else (bif bt v 5 then (bif bt v 6 then (32,7) else (30,7)) else (bif bt v 6 then (27,7) else (19,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (17,7) else (15,7)) else (bif bt v 6 then (13,7) else (9,7))) else (bif bt v 5 then (bif bt v 6 then (3,7) else (2,7)) else (bif bt v 6 then (1,7) else (0,7)))) else (bif bt v 4 then (bif bt v 5 then (31,6) else (28,6)) else (bif bt v 5 then (24,6) else (23,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (21,6) else (20,6)) else (bif bt v 5 then (18,6) else (16,6))) else (bif bt v 4 then (bif bt v 5 then (14,6) else (12,6)) else (bif bt v 5 then (6,6) else (4,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65542,5)) else (bif bt v 4 then (65541,5) else (25,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (11,5) else (10,5)) else (bif bt v 4 then (7,5) else (5,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 11
def stoph:=Packed.hints stop_code
def stop_d_3:=stops 4 [0xd20c10012a9823d00,0x4c601c115249900357,0x1c095]
set_option maxHeartbeats 0 in
theorem stop_l_3:LevelN true stop_T 3 stop_d_3:=levelStep_fast (nl:=0) (nx:=[]) (stoph 0 167 [0]) stop_cfg (LevelN_nil true stop_T 2) rfl rfl (by decide+kernel)
def stop_x_3:=toC16 stop_d_3
set_option maxHeartbeats 0 in
theorem stop_n_3:4=stop_d_3.length:=rfl
abbrev stopL4:=LevelN true stop_T 4
theorem stopg4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 3 167 167 4 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_3 Wp hs=true):stopL4 Wp:=levelStep_fast (nl:=4) (nx:=stop_x_3) hs stop_cfg stop_l_3 stop_n_3 rfl h
def stopd4_0:=stops 40 [0xcd1839080cd1838d8,0xfa04a03081813ea000,0x66881809400020613,0xd9420004b8ed9a4100,0x25530479e0009260,0x5423cc1002092608f5,0x7d202a0417898a002,0x200186047750100186,0xc20d2c81001030a050,0xc31861840dfc840440,0x60c9420d5e411a00d5,0x9109822a4932407092,0x308a924ca00a115249,0x25531a13025531c000,0x499000018255320028,0x210709260d9420e082,0x13812a90c114506713,0x54544c30012a908ed0,0xdf31501ac87398c002,0x440a0e1be62a03590,0x22a23a63001155c99,0x84df9043822a98c60,0x24410008a88ea4410e,0x704553]
set_option maxHeartbeats 0 in
theorem stopl4_0:stopL4 stopd4_0:=stopg4 (stoph 17 167 [0x897b7fe4ffcabbff2,0xc46211088c42271]) (by decide+kernel)
def stopd4_1:=stops 7 [0x121a6630669c109904,0x424c640213f8c5402,0xe3110084bd598ca127,0x10283fe3150084f]
set_option maxHeartbeats 0 in
theorem stopl4_1:stopL4 stopd4_1:=stopg4 (stoph 1 167 [47]) (by decide+kernel)
def stop_d_4:=(stopd4_0++stopd4_1)
theorem stop_l_4:stopL4 stop_d_4:=(LA stopl4_0 stopl4_1)
def stop_x_4:=toC16 stop_d_4
set_option maxHeartbeats 0 in
theorem stop_n_4:47=stop_d_4.length:=by decide+kernel
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 167 167 47 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nl:=47) (nx:=stop_x_4) hs stop_cfg stop_l_4 stop_n_4 rfl h
def stopd5_0:=stops 40 [0x25c67cc73188214e3,0xb328cb001825e52060,0x18391214f5a70cb381,0x42001ab0c1ca10610b,0x560d931c00610b1809,0xc08542900235b31ce,0xc27f2e901ad90e003,0x1ae8e2340061820685,0x3952300030c1c2cea1,0x948500030c1ca40618,0xaa0010799a0030c1ca,0x31400668e334334713,0x80942b839518a6072a,0x1840c09f5080060971,0x260000610302854200,0x3012a6014000c2060,0x9f4a03346023e00061,0x25000613f9d4a030c0,0x12e0845d060019a301,0xf4300080422ea94400,0x20a141218a040c09,0x32a9440012e0846506,0xa0404f84430008042]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 20 167 [0xf2f088c72ee6694d9f,0x1089c462514890c72d,5]) (by decide+kernel)
def stopd5_1:=stops 40 [0x9f3482800972c6906,0x48328105811a511408,0x828254a2000971050,0x69440012a08d208004,0x4b8509a418004b8258,0x944500025c11a51000,0x9260d93e0008043b66,0x92608f4c0911ea63e0,0x3650900493047a5020,0x40425423cb1004823c,0x1825412020041208f,0x98364ce38d8364c70,0x11e8280109823d060,0xa06004047aa4154001,0x417898e00304b9af,0x209fcc75018404fa0a,0x78c65800cd10090500,0x1a6860ab850e638a28,0x85020d38c850c18a04,0x5fa32122ae020d341,0xe2039962ae02fc828a,0x6801df23d417895a28,0xef9c23d002546]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 31 172 [0x25108944b2112af5e5,0x27108d708d71890fc6,0x8b7f368bc622112946,0xf730]) (by decide+kernel)
def stopd5_2:=stops 40 [0x9a80106999c80a1c8f,0x905003be60c7400bf1,0x31c77cc1c31cc2004a,0xa610020d3418c20287,0x12e8126398400bf20,0xe04b98e0025c76ccd0,0xdfb863dc4009520a02,0x812e80060957c80801,0x8130c00609b3c808c2,0xa0a8001841e5040061,0x303e8cd001841ef4,0x3c47e72800c6c27901,0xc2a08e0800c1c28498,0x18604f203d00063c1,0xdd5047040061079410,0xc7902d21001841e1,0x7902d05003023ba668,0xc14210176a16638010,0xc27e30b2840030819,0xde942501840c2ca100,0x9406103242821840c2,0x6fd03001840c0db50,0x30818112a1000c2]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 34 172 [0xbfadf2f4bcbfd2ff73,0xf102c802c88e1c0b22,0x1e205991c3d702ccae,0x7102d431c40b400b3,0xae05b805b005b]) (by decide+kernel)
def stopd5_3:=stops 40 [0x18182a1000cd103103,0x3001840f0a0600308,0x1850275001030835,0x8c20d2c75061e12c75,0xc51248247861bf9074,0xe206fe419a20784b19,0x30c00850d31c01ab91,0x401d234281a00e940d,0x86803a468437d037af,0x801799a31d00d0bd89,0xd07023c017986d9a41,0x9319014591e6107031,0x9480c2028b31d01410,0x14493054a21309260a,0x24984a528249878cf8,0xc94a05124c2528c4c,0x4814493064a3130926,0x549264c00062498325,0x4932401825531e0184,0x93280284124c884c10,0x3210709263a0006104,0x5124c3868c001449]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 55 171 [0x16c016a0168016a572,0x3016e01700170016c0,0xb94bcbf52f0e5e5edf,0x365c0b90dbff2fadde,0xec02e802e402b402e4,0x2f802f402b802f002,0xc02502f402e802fc,0xaf00bc00c000be00bb,0x30002e4f40c000bf00,0xad3d0]) (by decide+kernel)
def stopd5_4:=stops 40 [0xe124c840a249836518,0x25521a33025521c228,0x491010018255220228,0x9e228a0ce24424e082,0xc004aa4304255211d,0x1c09530c00609523b4,0x4aa0600304a9640c3,0x206182542b4c30018e,0xc20a35030c506704,0xa7b331c008242a2818,0x638458a3851e818b48,0x818a38f6e638a38f6a,0xc28f8c818a1e53851e,0x7afe31c5147c630c51,0x57b930c517ac630c51,0x80d648740486478a2f,0xf70df315017b87398e,0x90cc708b405ee61a02,0xe63a811203c5053080,0x2860010a1e63801081,0x104557263d002e4c19,0xcd10b90500217264,0]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 40 193 [0x8ac4b3eb1289047d2,0x8ebae431089c42291,0x5089b9f2973e3108d7,0x8917e66cc62431c9a]) (by decide+kernel)
def stopd5_5:=stops 40 [0x8844ce10b83b42b505,0x611d418454474b6009,0x6499c01310799c0042,0x531ad3045531cc7130,0x8c60018455320c2845,0xd9338e26fc761c109,0x820c7147137e430e26,0xc829c101da91050cd3,0x40098845221870424f,0x98475228822a23a90f,0x45100260d948860010,0x4c41e910c00213047a,0x324490e260c9488600,0x441422a99222930455,0x213244100061154c91,0x1b2910c0cd3898ec38,0x441450669c4c861c4c,0x8e00414098e19a7042,0x8e20547d18ea040a89,0x8e00317998e20834b1,0x8e0032899860042889,0x3344076a0a0042089,0]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 45 202 [0x8c4224124412452112,0x16e2112b88442251f8,0x49449e4a0484482211,0x84462b124908934913,0xb4844222f4422312e8,0x94d24d29]) (by decide+kernel)
def stopd5_6:=stops 40 [0x1573f206a2a28be4c7,0xa2cc71451718cb08b,0x6319630628914cd157,0x6998e2ae12298e2891,0x658c18a243334528b8,0x658ab8486638a2438c,0x818ab8522638a2918c,0x8e28cfe41455c1e5fc,0x47a02f923d004491e2,0x2d518e80a448f4048a,0xfe31d00a586998c805,0x64ba010936331d00a5,0xf9aa8042439cd640a3,0x31901c10931d008486,0x509402126b20109363,0x8486f9a88042546cd6,0x21263045a010934900,0x4cc740f761be6aa038,0x2068068ff18a8068c3,0x73080224c708b30815,0x3081ef4c73080be4c]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 23 208 [0x5e6cfff2f8c92f6ffb,0x4890c48bf57fe5e45e,0xbc62912]) (by decide+kernel)
def stopd5_7:=stops 10 [0x4048a638459841f903,0x29131cc201e5fc8198,0x24723d03dffe31cc20,0x4011263dc41c0c713f,0xe205481a02935463dc,0x22e]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 3 167 [0x3a92f2f]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++stopd5_7)))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 stopl5_7)))
def stop_x_5:=toC16 stop_d_5
set_option maxHeartbeats 0 in
theorem stop_n_5:290=stop_d_5.length:=by decide+kernel
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 167 167 290 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nl:=290) (nx:=stop_x_5) hs stop_cfg stop_l_5 stop_n_5 rfl h
def stopd6_0:=stops 40 [0x29c00edc67101db8de,0x8d70026788e3133213,0x4cb0026638c7133203,0x52adf04a54bb018885,0x14748f2959c558029,0x8980429d78821421f4,0x80621c110a318a11c7,0x1e6310e3cf10e0a33e,0xac4718e41523d04c71,0x318991c60315e32c03,0x32c05cc471803188e3,0x1c6f382952e80124ca,0x3e471bc01c0e33c838,0x33e38cf00e0719ce0,0x67c40241c25c67cb70,0x2a652260147c119e00,0x328d39815328e31408,0x40946d988528e31415,0x3a50442c5]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 27 167 [0xfbefddd089ad276b87,0x5d75fa5089070e60ee,0x3594cec]) (by decide+kernel)
def stopd6_1:=stops 40 [0x42c50e946dcc1d28eb,0x4a4170410fa001874a,0x1825e51e6004029411,0xa11f3e8006100a5286,0x8728db002814a42c14,0x847d1a141b328db143,0x519e28e0294858a052,0x1290300ba51d20025e,0x54a32ce4a2ac0061,0xc35619013214725196,0xf06ac3072642ab4035,0xc02b0c1c870858c1c6,0x80ac38221c2163821b,0x2b0e34838858e346b,0x7995871ce1842c71ae,0x1a003561c838aac38d,0x30858c049928015872,0x45f67b000d58602588,0x90e015840c04a3560,0x15840208a30010b18,0x10b04110e]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 37 169 [0xf967c50890bdfbfbf7,0x6397659fcf8c4a211c,0xdc23dfdddf718f7844,0xf7d0884462431af]) (by decide+kernel)
def stopd6_2:=stops 40 [0x582348380ac1220907,0x120e0042c11a418008,0x7ac0847cf6001842c,0x5c5561c335c00aac09,0x2ab0211f4585560d93,0x610142838a3958120e,0x486a8015840251405,0x8f015841641d40010b,0x3b86042da3b840c214,0x4e724b0852bc216d04,0x2bc30c85692a300821,0x35b39d0028467da297,0x93507308014241cc02,0xa10fa04f8656980508,0x88fe18604f9f45fa10,0x214284ee5010a5697,0xc0853e821428421dc3,0xc0853386042c43b830,0x428433c80428437800,0x48877061842843b800,0x8508670428]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 52 174 [0xdea5dde7e5f4b3f5c5,0xff9ffb9d730473e5c9,0xbca6f65f7e9bbc47bb,0xfebb69bd2f942262f7,0x6f6f08b794fe7e8935]) (by decide+kernel)
def stopd6_3:=stops 40 [0x9fa02148f0010a68cf,0x24a8c04294e0030429,0x8476181908e6001864,0x10821cca21043b540c,0xe52ea4257a88410ec3,0x35b29d04223c014b95,0xc4224d31cc20846398,0x30c0a13e802918233c,0xcce0c3040cfa27f1fc,0xcf2820610ee003040,0x8cf0020610ce002061,0x92a001840ccf002066,0x1c8d005252bc006196,0x72437470f193e18640,0x5acfa0c3ce32026500,0x1e933878c3649f0c30,0x10e3f010e24f3f000e,0x72940010e0dd430944,0x10e1174380061808,0]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 49 177 [0xda6b638a11ccbcbbf3,0xcbcdefdcfd75bccde2,0x4f3c5e112f317a6cc3,0x213f6f6f08b7904480,0x3c5db404f238442203]) (by decide+kernel)
def stopd6_4:=stops 40 [0xc8e086f0013504390d,0x438229801c0e088707,0x3800a0821c87001350,0xc043962980010e1194,0x8721c0010e16d43807,0x80010e58694c0020a0,0x2c10e4714000438d29,0x8f33c0020d933c2f43,0x7cde000872443400e0,0xc0cd04382b4cf04384,0xe5466a809f1c66801d,0xb1c65804191c658d28,0x4a6668041d1c638041,0xb1c678e0a15466a81c,0xf8a3d801eb1c67001e,0x38714de5000a64721a,0x38714ce0038714cf20,0x6ca38c73652038d700,0xe08870025518390e00,0x1c1860e1674c8012a8,0x1c1059d0e003070b3a,0xe342ce8380]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 20 181 [0xa7bfbdd2ef5ddcfbd7,0x22531aeed708f7b53]) (by decide+kernel)
def stopd6_5:=stops 40 [0x1830a7d000c3859d07,0xc307234186341c8d06,0x39e2140030c1c85000,0x60e43060e546e0018,0x22a37400c1ca90c500,0x45486a80038221a38,0xa8dc0038d9c221c007,0x15218a000e08860e08,0x71a43471a546e801c1,0xe35c00e34a90d5000,0x3da388f00e8718ee88,0xe4f800d923c70e391e,0xb8719a0083c8f0041,0x46e9c1c47801c90cd0,0xa90d500030e43430e5,0xb1c670e0ad23c0061c,0x81c63801c14667000a,0x1d11519ac072a33401,0x39238cd50a4e38cd]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 50 182 [0x42368c6d74a36e4639,0xbf5ddb5db5db6d76db,0x23df993bedd2375fbd,0x24f38f7e65dce231cd,0x19f776b8453f3]) (by decide+kernel)
def stopd6_6:=stops 40 [0x6a81c10266a82c38cd,0x519aa072a3354481c6,0xca8cd1d19519a10639,0xa52478e0e35466f41,0x5fe38cd00385bcce0,0x80b838c70038c04cd0,0x800871c67000871c67,0x803031c668041f1c66,0xcd0060a38cd00f8e47,0xec000893cec004ae38,0x320c6d208f2004a208,0xb88c0498060971809,0x206025083022fb3c83,0x4fa5418602549c000c,0x4000c302852a001860,0xc04a968500030c04b,0x1741825c108b9ec003,0xe000845d5258004021,0x81813e870009718090,0x12980040c0a143800,0x103012a531400103]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 59 190 [0x4dfcedefafdfbddb73,0xb9845bf9bbdd126be6,0x69d8967211f652bb6b,0x491e88c5624924b122,0x431a8844bd089247a2,0x518897b1108cc6a2]) (by decide+kernel)
def stopd6_7:=stops 40 [0xd8a0604f9d850a08bc,0x58a027c21da00a1411,0x2e08464f6002820952,0x32a92c0020108ca0c1,0x438004b82088700042,0x20284221c00404f84,0x115298a000804114c0,0x44a1404f843b000804,0x85b55258007bc10,0x8825486a800122090d,0xd18e0025c11a41c004,0x7002027cd20e0025c,0x20b0234a3001014269,0x9528aa000804694500,0x4b1404f9a3b4008046,0xc12e20a08f6505811a,0x504a92c0020414120,0x1e80024411a54a6001,0x82408d28812a08d,0x4b0d28812e0961a4d,0xd28c0025c11a418008,0x40234a2001008284,0xcd2580040234a94450,0x876]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 69 197 [0xcc1bc0cb1d03282b5d,0x330033403340330140,0x6f0334940ce3d03380,0xf019e57ced940ce1d,0x6800689ed7033c034,0x1a401a201a0660688,0x5df81a64a0698281a4,0xaa01aa01a857940d42,0xd500d62b819801a401,0xb81ae0b5c0d600d700,0x1040334034c140d82,0x1b057]) (by decide+kernel)
def stopd6_8:=stops 40 [0xcae9f24a70027e08cf,0x1e9c003d78cd00e8f1,0x3e492608f3e0926041,0x2447a11e7c9208f0d9,0x4823ce9104823cf1,0x3082409410c12a08f1,0xe09621a00254119a00,0x364d714d870cd70012,0x4838a6c0847d1614d8,0x8f41c010891e28e360,0xa62f9306c97c004020,0xc11e77084c11e7b11e,0x23cc70011e1b267804,0x479da11ea8bd0020,0x9220a0023d51daa0,0x5f3cc0060970483801,0xe83800c12e63860973,0x3080a141c0061013,0x12a5154000c20128a,0xb253880415a63800c2,0xa04a8dd984]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 82 217 [0x3891c4be732d7d7dfd,0x94235ca271294b7e51,0x391ae1118d729463bf,0x78c44a235dd0895c42,0x235c22d118845e2312,0x992f1211cc632e79e5,0xe49d259f08d72ae652,0x1297d4e918ac5424b3,0x66efa7529d2b]) (by decide+kernel)
def stopd6_9:=stops 40 [0x2812a43540014090d,0x36447cde140885cde0,0xe06c91e70106c99e08,0xcde1450e4fa958a27c,0x38678a05f8dd140834,0xa6870a3850e67a958a,0xa30628e0243451c041,0x28e028c858a380bf21,0xf0cd045e8ab870120e,0x95ea0304f9da00bc4a,0xdf1fc0066823b4013f,0x9f0080119e0839cbe1,0xe7379029693e3be80,0xe0233d0020df375002,0x8964d7300951da80,0x3d877cc16e80964974,0xd7006100241cc020e7,0x1630814b4d71df3080,0x20041be8a98400839d,12]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 102 170 [0xbb760708df02bc2cf3,0x769981d801d667f3f9,0x81981da66077807700,0x1d637f3e0790078807,0x7619e7c0f000ee0d8,0xc400bb00f100ef1be,0x62807981039c03cccc,0x3a40318cf3ee07400,0xc0f43303a8031c02f0,0xf61d81ea7b981e867,0x7b8dfcf97cf32eec,0xa9ea781f201f07a07b,0x1e14bedfa5eef52e07,0xfb3d2fcc0fa03e607d,0x979797cf52f03f0d40,11]) (by decide+kernel)
def stopd6_10:=stops 40 [0xe6012a394c20380907,0x4b82434004b85099,0xb9633c004b9af99ea0,0x96678009708333c004,0x907502027ccd0012ef,0x8d88048380409100,0x876d0d5020b02434,0x2133c4041825486801,0x20e0040216f4380084,0xc008044b68380b8201,0x40b98241c00825b31,0x746f046ba56be68de0,0xa808904762835d2b4d,0x15b7012a396e025476,0x2503017100241c96d5,0xa0860957c78800c205,0x12af8cd00184127c,0x51c7df90d7cf1470cf,0x7983c223f6042843b8,0x6385a84395c60e16a4,0x52f1016a]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 79 253 [0xed965e9178c4b3cf87,0x5492aea92491f61253,0xe651afd12649369b29,0x1629289a4b24b44b84,0xff047d0fd1d88aa923,0xf76deeecd4d7b7bfad,0xa5be5ec44b7edd8fad,0x515ff90c7d6fe641f3,0x696b8b5ebc]) (by decide+kernel)
def stopd6_11:=stops 40 [0xe23dd05a94e16bb8ae,0x202d4c70b5705705ad,0xea0b523c26c2d48f6c,0x10a6263f41016a63,0x60c30b224a830ce07d,0x75061752875181858e,0x512a1e128570ba9478,0x1d695299942b830cd0,0xb29c30c15d3e830c28,0xe0384fc0bbbc47ba0b,0xd0bb7057003ce0ec3c,0xa0007099a17a78384d,0x1826cf1e200385519a,0x1b083c82800cd8f242,0x1a8f19a0026cf19a0,0x6986478e50078534cd,0xb30018f224a40683c6,0xf206185c4f1e218604,0xa00063c94800c20]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 47 262 [0x616398c4e9abcb29a5,0xadd95d75bf2ea6157e,0x6d7ae1108d72dff7e7,0x5cbd8fc3c38fe3f70f,0x18e423]) (by decide+kernel)
def stopd6_12:=stops 40 [0x68018123c0063de929,0x107bd21aa00083c8,0x803093c74803c11276,0x62193c90863613c78,0x84f19a0086441e4140,0x11f9da014d4f19a00d,0xa99ca00f11f99ac0f,0xc3ba7c8e08a995a60f,0xc3e294804233c66863,0x28c9e1eb0e13f00063,0x31e0e14240063c1c,0x78384f50078385e212,0xa9b99a38200384cd30,0x1e3d001e0e14340070,0x7c800c20f20218604f,0x47040063c948e0863c,0x18f2420031e1dd4a,0xc09e3340183c72f4,0xf0eea1a3820041e434,0x392b7a001079050020,0x878e500fa278e51c15,11]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 90 266 [0xe1ca399c4ab90fe387,0x8d720fbfaf5c62118,0xf68443db5cab844387,0x747e1e1c7f1fba7f5a,0xf18dbdfdf31ebe84c7,0x35c225ec23de40557e,0xfc70f1c6291af5fd27,0x12af2dbed2912ae111,0xebda45108c70e71ae9,0x12db5]) (by decide+kernel)
def stopd6_13:=stops 40 [0x7902ced007821cec,0x206079a0d90c2ca7,0x106d663800c1363103,0x8405d98e176a165780,0xed41764784d85d91ed,0xe86fd915a305dc57ce,0xf00186604a830c1373,0x2c0061753ac5d48fca,0x20c307ccfa00186684,0x103242860030818594,0x4a1a8001840c50c006,0x30819e943001840c5,0x833461761860449f40,0x11b18596200186704a,0xde92a50186164a8006,0x2129e81861648830c2,0xd60030c0db4a940619,0x186044a540030df9,0xc303052a0019a30eb,0x1841a75800c3c27580,0x9022e8380425546780,8]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 77 275 [0x1603e441150883a95d,0x1f38e2daeee1c11601,0x8c808c008b94d31c7f,0x9046caf4d3c5208d00,0xe808d95104700464a2,0x480af41208f808f008,0xf98823402440704840,0xc11c117012337f3d3b,0x1250c092008c939208,0x36024c4e4f149811a0,0x15c11d0126011c2382,0x900480047caf31208f,0x3d04880494048404]) (by decide+kernel)
def stopd6_14:=stops 40 [0x1efa637801022ea907,0x91e6da482579448a99,0xcf289c8faa6794485d,0x7a1492095e2109c2ec,0xc2ec21cae101764826,0x40ce087214880bb31,0x1859460027e30b21c0,0xe5020616438008d88,0xe502064843440c2de9,0x8101766780103036d0,0x81811287001037e67a,0x5daa33c00828533c00,0xf099e0040c0c143840,0xb9a0dd0405d98e0040,0x4ce00214ecc7002060,0x5c307dcb1d4582647d,0xc2c731653d2b8784b1,0xf1bf9056a9f962bae0,0xf0020dbcc500856a8c,0x6d0b5f5ccf00436a8c,0x2a08821c8]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 67 201 [0x1c12733049c3738e5e,0x24e470e0939997ea1f,0x23210230022e07d6e8,0x46ccc2208d0094128,0xd012933f411c01293d,0x38720478ae1c12a011,0x103825067e82407b1c,0x825002482febe5b412,0x3fc094809316eb34d6,0]) (by decide+kernel)
def stopd6_15:=stops 40 [0x119548380112046507,0x17708770050d2bc008,0x421f418611210ee0c3,0x950bc85a843b83ec21,0xbc60b043983ef41408,0x344069c71bc404dc21,0x101e6110620385ec22,0xbe10ee543177087d00,0x43e86a461c21f42ee2,0x77667d9087d0d48af8,0x87081ab54678448488,0x105844422940047008,0xb04518009f96088700,0x394082c110e0023620,0x940890110d105bd044,0x224221c00406d8443,0x8830010182110e002,0x50d5844843b8008173,0x3bae1608730f796087,0x61035a81844840e3,0xe94c793a1cb25d3c4,0xc66e21d29897530371,0xc074a069]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 24 299 [0x6ea7d963d7846f24bd,0xbacb2da6fbedd4fa69,0x22f36]) (by decide+kernel)
def stopd6_16:=stops 40 [0x91a130c3a46850bcea,0x1eae0ce00a8a47a00e,0x3402a491e0151c8f00,0xf50c1339407ac83,0xe0152c8f001ea10e67,0x20aa9070020416420,0x122e0ce00a9a47801,0x819e010c4244a6d070,0x419aa0244b19e00247,0x33c004886d99ea0246,0x12211267800917db,0x4886099c00244304cf,0x534638009108733800,0xa41800830d34838009,0x41c008e069070021c1,0xa81058d20e004fcb1a,0x81120d20a20b7a3483,0x6d9a4180080db3483a,0x9070020224d20e0040,0x80c1348300101826,0xdccd21c0040439a418,0x340bc91e0036c]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 28 300 [0xe2b7b79007e64bc8c6,0x7b69af9ff7b3cee273,0x290a57d22de4df4d]) (by decide+kernel)
def stopd6_17:=stops 40 [0x133c02a791e605e4a7,0x2b813e5023f8013f55,0x3cb11e63814e63815e,0x8f1514457988962bcc,0x39a53984058c74058,0xafd0b8a1dba0a74af3,0xcc7394e87595eaa650,0x28b27cdd57143b4c14,0x405039cce4043a478a,0xcc61f74a7405037ccf,0xcc80a0d198e60a0849,0xc61010e98e60a0739,0x405037d073080a073a,0x1fbb8ce00aaa4798,0x9c01d07e98e0155c8f,0x733802ac91e003f5c1,0x84ae7dfe05e800fd08,0x30718923c625f]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 54 262 [0x627da09911ff1793cd,0x6667ac1323394d9826,0xcf582681b331b59782,0xd4d41350c62fccdafb,0x7eb04d83666d732f04,0x15cc5f998bf331]) (by decide+kernel)
def stopd6_18:=stops 40 [0xce6100c59ae312e0ae,0xca7744097cf6304381,0xe7e51fd0cdc15ce9f8,0x25219290dd2098324d,0x8156c9720983252238,0xc5dc7600105b721c,0x975e41400610d24818,0x105907002087cc700e,0x3e638010d25f33c03a,0x2fa0ee9f9ca70021a4,0x22dd086a0601d0869,0x4b20e01d086aaea060,0x4e500e87e4e300e843,0x88f00abf78cd00e831,0x8b78cd003f378cb397,0x8254c7004af78cd001,0x8a0ce19e715848f001,0x84a5380c493054a602,0x4c03124c1929c06249,0xc7c4c2498e80c20926,0x5124]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 65 311 [0xfb2c5c7d794d9e65fe,0x1abc79bd25eabcb5f5,0xcc1ebca1e50e6ae4bd,0x925cb25f3add876fb7,0xfb912f6ce722739378,0xf198eb497228caf198,0x1e9044a2]) (by decide+kernel)
def stopd6_19:=stops 40 [0x2003124c940a2498d8,0xcc104922421825521e,0x610492282284124888,0x14492212709243a400,0x255216228e12488480,0xc12a49030020924404,0x254e30c12a47679800,0x254c30c28254d30d30,0x1650c31c1049030018,0x18e0824a1800c209,0x28338758610482b503,0x28338858a2415a6586,0x69d628e120ad42c30a,0xd99e0090a89d600314,0x33c004a9633c004a91,0x70570856321c00828d,0x629d8866e03e4ee435,0xdc19c01595c19c01c0,0xcee0021c1bba0c0159,0xdc00de5c19c6f2e0c4,0x1bb80f93b8625c07c9,2]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 94 312 [0xa112828e1b051822f6,0x286027c5c4fa0a400,0x9402920280028a0288,0x30cf82920282029602,0x50c05300528050805,0x3d053005100530052c,0xf053005340520f4145,0xfe5053c053c053877b,0x544cf829202a0029c6,0x69b09ae0a899f05280,0xe02964782a402a06b6,0xf05500544054ccf829,0xa0ab00a600aa80a899,0x154015301520d82ae4,0x701560155014d01550,0x6e7c15035d7266815,0x373f2d782ac4a0a9]) (by decide+kernel)
def stopd6_20:=stops 40 [0xc003087083005ce0ec,0x8e0ce0029c19c71c15,0xc1e6838a7e938678a3,0x3923db0843931c0082,0xecd71470a3ce709b4,0x85cd716914d8c714d9,0x1314d95a42dd1314d8,0x8d82dd0708b14d82dd,0xfb14d8c714fd64b8a3,0xc43a838458a38d9031,0xa0e28e360d341c51c6,0xc51c6df9071471b076,0x38da320628794e3640,0x2c4c2838a3851e638a,0xc541400826131c008,0x698e0042b598e01b08,0x299a00421e98e0042b,0x8a66967ed2bc004d86,0x38638a0ff486880d41,0xf1f907145ea438a2f5,0x1473c4640c51c]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 38 344 [0x872378cea357f65f65,0x6251f66520edf2965c,0xfcb7dd8f5cd5a58844,0x62df28b44862d]) (by decide+kernel)
def stopd6_21:=stops 40 [0xee53984120c741208f,0x1907399e2890c9f302,0xd0320df335007691e8,0x439835929d03214b31,0x7ce530c839ce7405ee,0x639840c839d0730c83,0xcc20641be8298401da,0x67bf78f61166103240,0x2b795efe23f8043fc0,0x7800ac067e011f2f80,0x99e28e6033c56011f3,0xc47f01a1719a034078,0x8f14ae24f8037b23d5,0xd333c53f993e70dec,0x7f51fc51c18d32c522,0x1caf7f71ed5cc3249f,0xfd32cc6618739d5d46,0x4480f141c51c1]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 50 354 [0xf2cf5f8bfdf4bf3f73,0xe97807e18bf3f65fad,0x8f8bcbedccb26cc225,0xe62897e7ecbf4bcb32,0x2cf3f9b7c625]) (by decide+kernel)
def stopd6_22:=stops 40 [0xf15483a800203c507,0x78fe004078fa41c008,0x81e57a8901e276a0,0xf8b930549e80143caf,0xe8b930649f8b930949,0x4882805c98ec10b931,0x4500184076a0e0042e,0x610b9528a0030890b9,0xa42e43442e0ad31c00,0x29f33c00a5ca90d002,0xf21a28e2e0ed43451c,0xaa2800cd5c768a38bb,0x21714fa8a003085c1d,0x505001842e8ca0800c,0x4885c15a628010b82b,0x6910ae0ed3b4e2e8c7,0x52e29f43400a5c1da8,0xc53e868014ba321200,0xb4ed147174642451c5,0x97a01710899ab83b42,0x113a401baae33573fc,0x2e1]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 51 360 [0xdebf42231288726e52,0xe2f42211288a592eee,0x7d1462428445173e1f,0xe143fc2e7fd7423e84,0x3bba11f45cf8a1f]) (by decide+kernel)
def stopd6_23:=stops 40 [0x802e0873b15dc3b4ad,0xc4c152732611d0a93d,0xe4c3865f0a4c1526b4,0x9dc21308e9ec98844b,0x293b930f197c01308e,0xf2f852612937a6261,0xc1926f4c4c19277262,0xa63d80064c192870a4,0x2131ad30426398308a,0x8e262b800610990614,0xbc2930e19bc0052633,0xc71471319c29306c9,0xda90ed0cd38579c109,0xcd38679c49f8ed381,0x27e43451c0ed48868a,0x3248f0098324cf1471,0x4a4324de0021318e00,0x21318c01306499c98,0x291244c23a15291340,0x4c4c15]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 86 311 [0xc405c02d76cadebf6d,0x93b205c805c005c805,0xd022e0ba045c17309d,0x5d005ac205ccb6905,0xc05d805d405b0205c4,0x601783d050405d405d,0x172017701780142017,0x14178016d01432e24,0xa4505e005e4051005d,0x417a0147014601452e,0x5e005ec052005e81,0x5f805f4053005f005e,0x17e0179017d0505f00,0xa0bd80be86fd05f0f4,0x16fd8882fc0]) (by decide+kernel)
def stopd6_24:=stops 40 [0x1c3487e0a4c1529114,0x11d489a26211487e26,0x21f801308ea44b0426,0x226847a9921f898365,0x4c11e912c109823d,0x261294896261e3487e,0x3d21f8293094a44726,0x911c98983252258988,0x3260c948a60a4c192,0x4c91240c22a9922680,0xc91441421324452608,0x910c389921d8003084,0x382930e1a447000a4c,0x51c4c910c149836522,0xa704243145240bf344,0x884815a62803821220,0x669c48868669c4876,0x62a910414712464245,0x43340260c948868010,0x11c00213244140064a,0x4c192910c4c2521929,0x59220a00426488200,1]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 80 312 [0xf01810180017f2dbb2,0xa6f241822fa4181017,0xe418301822e241832e,0x9030a1b2e40c20ec9d,0x200c100b5840c286cb,0xc300c000b6040c280c,0xa0c300a080c400c380,0x60312030e028403127,0x3060302031002da028,0xc2828314028803120,0x28c03040a0a280c48,0x80c600a4028316028e,0xc680a600c480c480c5,0x18c018d018a3c0be80,0x25063414]) (by decide+kernel)
def stopd6_25:=stops 40 [0xe08fc838638203b507,0x15a63863822320618,0x88a8600308e0839c1,0xc0061022281800c20b,0xb0a8a0e00309f9641,0x1059070020544c7002,0x2b4c70c20b7a41d406,0x82800c20c5d031058,0x83863822420ea03089,0x3081ef40c006101b6,0x9a210700184044a0e0,0x5483800cd1063800c1,0x300184060a0e18e08,0x1041a63800c207dd,0x818f4080061010e83,0xaf262800c23f20e003,0x15a638010632638010,0xc8c658a39f8cf10632,0x5398fc53980d329c51,0x7021caeb9f8a7b81a6,0x1471519e00506699e]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 67 381 [0x373a418e33fe90c485,0x5a8190018f13a7324d,0x32003221a5ca9063c2,0x3247a5938d24b56448,0x95483284bee2483260,0xaa6fa494a28904e04,0xbc9289289441960195,0x45941912e27d289f7d,0xfedadf377f6d4f3771,0x7fb3]) (by decide+kernel)
def stopd6_26:=stops 40 [0x78a38ff6678015f8cf,0x15f82b4cf141da15a6,0x9c7098cae1471ff4cf,0x49f1573f1ce0051319,0x8444cb002b819e2822,0x5168c65a81458cf002,0xcf502a419bd051631c,0xcf0028224cf002836c,0xce00287dccb0028304,0xe29ffd0ecd7002821c,0x7c008b48a33c517c93,0x2a2d228c7169145f26,0x121735c50c690b9b6a,0x4c66d0fd8afc678a2a,0x94cb147098cce08b14,0x30611628e216116709,0xab8710308b1473f216,0x48a4f8a39006658458,0x28e14599e28a449f14,0xc510e99e28e088996,6]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 45 407 [0xdfce3fe4369bf9b7c5,0x20f307983fd2c7cfe6,0x70f0f99bcf34f30473,0xf0b9f6f8708e659878,0x6cf3f9]) (by decide+kernel)
def stopd6_27:=stops 40 [0x1570874c71443b18cb,0x62834ccf1470914cf,0x69c642c52bd86999e3,0x69a0e2834e319628e0,0xccf157034cc71570e0,0x4cd14715f4cb147090,0x8e283b63196306283b,0x1628e40299e2ae0769,0x8e14899e30628794e2,0x13f907147201ff20e2,0x42c50f29cfc858a390,0xc838afd18cb1473f46,0x5071573f18e2ae1cf,0x670a38afe678a39f91,0x818a383ee658a38afe,0x851c08733855c1e538,0x21e321428e0c7c642,0xc640c55c391903147,0xc98e28e28b98e28e22,0x9a1da5ea088fe28e28,0x50257866c0595e1]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 100 409 [0x8a259d7e6f91b32ce5,0x12cab3975cb9ca62c2,0x8c112c6b394d995f43,0x639fa51cc52ceb22ba,0x89c8787cf3cffa11cc,0x9be512e6856f907878,0x96f8c4b8a1422df2d2,0xd2f0b91f4b3a00fc8a,0x2b7c38c73f4dcadff7,0xbc5be28b165cf3f28b,0x5d241567e08]) (by decide+kernel)
def stopd6_28:=stops 40 [0x62bc547d15ea0544af,0x1444af58190569069,0x800cd0ed3b4020895e,0x80401be6780401ce67,0x60c9f40a88f4010247,0x4a00e733d02c293e81,0x407039ccf16940478b,0xf33d02c493e8161c9f,0x7ccf1fb40478fda00d,0x4ccf407088ccb40703,0x73f19e8034c8f40703,0x57a03918cb41f88f40,0x9cd6008052cc730112,0x1d00a586f9ae8052c3,0x94c0a5aa39d01c14b3,0x9810936339cc151aa3,0xc60424d8ce6402124b,0xaa01a30e735d008492,0x403461be6]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 113 399 [0x64c8f696b494a52f7,0xbccc7bd032c7a0ca9e,0x8bfd9e7e93940d319e,0x9e7ed79981a70bcd99,0x26ab3d729b3f4b98b,0x2a114df9499a36b06a,0xd262908a6f83521354,0x1aa0bebe6f41a62517,0xfaf9bd3eabc5fa9798,0xbed06a82f06b006ac2,0x9a97835a035c035a18,0xbcc0d880d817120d7,0x1b201b401b30bc1b2,0xc2f3de81b701b601b5,0x1b501b00bc1b83506b,0]) (by decide+kernel)
def stopd6_29:=stops 40 [0xe0d198e1168068cd3,0x10073a0e60e0739ce8,0x6f9e62d26039ce7006,0x600c200df41c22cc0,0x307088ce3001166102,0x401a67380308088d03,0xc2008131cc20fc7398,0xef006102066102a31c,0x2058335c0184119030,0x200e741cc2058535cc,0xe741c5a4c2031c5a4c,0x9ae6102c39ae6101c0,0x1e035006f9ae6102c4,0xecc2031c7ecc200df4,0xdf41c22cc200df44c7,0x308b3080e2066101c0,0x381a68398407088d0,0xe7e41cc200d331cc2,0x1e538819841f8c7308,0x224a73080e4640cc20,0x80f3a822cc2c59c660,0x22c7fc68ce308b1ff]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 124 438 [0xe806e42faf92c4bcb5,0xf3ccdacbcc8ed66606,0xf2e72e7ebe0dd9998b,0x6f036697527eb94c9,0x7981bb3dd897955f2f,0xbd0bcc5e62ff17cb99,0x5e5e9053ff2ff17f81,0xf333179787af837c7a,0xf0b1650f9f0f2f141b,0xdac1c00baacf5ca62f,0x838217ca0dc9912e68,0xaaf838617838417542,0xa58a0df80dd171f4b8,0x62cb9e7ebe5e0e0999,0x352f366606f01]) (by decide+kernel)
def stopd6_30:=stops 40 [0x13fe0678058d105907,0x1f033c008d88e08380,0xb19e0163c41641c404,0xcf5023620b20ea04fc,0x537d1058c7105891c,0x203150500b2220315,0x61b6678010b2663f40,0x406da0e00bcc8f005e,0x44341c028991e01654,0x38808308933c008089,0x10526638010182b2e8,0x8a63801010eb328300,0x6dce053dce05780108,0x629c46c91cafe06fe5,0x8131ee202c63acd9,0x2666808110c5396e2,0x99a02054314cd0018b,0x800870c53b0040b862,0xc75103256a8906e666,0xcf010361b667dc4120,0x2e04495e02074224]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 46 306 [0x106f8388666cc51fc6,0x84a0c905118b7cc607,0x68473edfd7e834c032,0x53335a0e215c1c51bf,0xfcdbee98d99b5b7c1c,0xd31efad]) (by decide+kernel)
def stopd6_31:=stops 18 [0xcb70a4d51cf70224a7,0x4cfb881518f7111d51,0x380b8823206010fc30,0x3bc05c408180405266,0x6fa0e02e200e741c,0x6818008bb881030171,0x800874493b005c4044,0x21d674ce0010eb3a67,0x87338040f84399c00,0x88b0466780821]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 35 454 [0x62557dbe316fda4df2,0x862dfaf9bd9732f422,0x8e666feb6f992ea6f9,0x25765cf3f5f0]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++stopd6_3))++((stopd6_4++stopd6_5)++(stopd6_6++stopd6_7)))++(((stopd6_8++stopd6_9)++(stopd6_10++stopd6_11))++((stopd6_12++stopd6_13)++(stopd6_14++stopd6_15))))++((((stopd6_16++stopd6_17)++(stopd6_18++stopd6_19))++((stopd6_20++stopd6_21)++(stopd6_22++stopd6_23)))++(((stopd6_24++stopd6_25)++(stopd6_26++stopd6_27))++((stopd6_28++stopd6_29)++(stopd6_30++stopd6_31)))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 stopl6_3)) (LA (LA stopl6_4 stopl6_5) (LA stopl6_6 stopl6_7))) (LA (LA (LA stopl6_8 stopl6_9) (LA stopl6_10 stopl6_11)) (LA (LA stopl6_12 stopl6_13) (LA stopl6_14 stopl6_15)))) (LA (LA (LA (LA stopl6_16 stopl6_17) (LA stopl6_18 stopl6_19)) (LA (LA stopl6_20 stopl6_21) (LA stopl6_22 stopl6_23))) (LA (LA (LA stopl6_24 stopl6_25) (LA stopl6_26 stopl6_27)) (LA (LA stopl6_28 stopl6_29) (LA stopl6_30 stopl6_31)))))
def stop_x_6:=toC16 stop_d_6
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_6:1258=stop_d_6.length:=by decide+kernel
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 167 167 1258 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nl:=1258) (nx:=stop_x_6) hs stop_cfg stop_l_6 stop_n_6 rfl h
def stopd7_0:=stops 40 [0x7900439f23c286389f,0x43858413e3b800e7c6,0x717e085f4bf000873e,0x5b85f4fe200b71fc3b,0x5b8ee1db8beb5b8be0,0xa5043e816e9c77000,0xb7133c45989985496e,0x6023d84cc716e26768,0x8023dc4cc1043d84cc,0x14e39c00998239c4cc,0x5843d860244b3d84cc,0xc442a5de259f2ec122,0x8854cf2008854df,0xe3ac0621213aca547b,0x38df2131212bf1090c,0x34be0024238cf20242,0x8013329c4cc816e091,0x8548f2042a4f]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 73 167 [0xd2efdec11b49c673ad,0x462f76dd773f94235d,0xb946d18ebabb9afdcc,0xd43f6ae11b5c463046,0x138b44639d7eec4add,0xc46d58cc75bc65b4c1,0x1e33aef3a46b]) (by decide+kernel)
def stopd7_1:=stops 40 [0x52fc00812133d4747f,0x98423af142087d6208,0xf58ad043eb11c09778,0x822742c300afc50021,0x4a5d8b0821c77e2043,0x1301c7de21c10fac45,0x8cf44f1c4f8b08e2bf,0x89d0a0e2047d00c43,0xc9500c408225588154,0x77622408d271881049,0x520311204948b08234,0xd0b082a877e2240a72,0x9e2041467d620ab047,0x3bb10212b3e8c62047,0x4af41304578b082825,0xd1822bc120a95e0968,0x78bbc44ce5dbac459a,0x31129c7580c448ebc5]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 82 177 [0xce80d604803e0bc112,0xb2f74e460887da3174,0xf2775eeffdd9fba60b,0xbae38f7847324fcf7e,0xba6dfeb3245d327208,0x89963df538ba6767ee,0xc1174d9862eea1b5d2,0x1c223123118]) (by decide+kernel)
def stopd7_2:=stops 40 [0xafc425a5de260c8eb,0xb0d42bf10fe9762c2d,0xc0ebc41065d98c4598,0x675ad08de8263780c4,0x6ad18de82a3780c410,0x8bb451945d800cf047,0x6517600924119e4932,0xa1453adc4a1453e8a5,0xe14533e50a2ce3ac04,0xf00492478024927c00,0x1f208bf7038bf7100b,0x5f007008ef20e011fc,0x9c0e2f9c021c7f3880,0xee01c023b9c07c823f,0xf19f0a92dc67c10549,0x23dc67c717e33f00b,0x28f822fc67c4]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 64 188 [0xa9044c9faa784c41ed,0xfcd74c1c83fbee1c23,0x532845d1493b822e90,0x2231379e7374824624,0xaeeffd08ba31cbff74,0x2cf5f89de7d9ebf0]) (by decide+kernel)
def stopd7_3:=stops 40 [0xbf04e08b70033e08ef,0x44e8e0c713e7060871,0xc082a65266082a650,0xd6182a651e642728af,0x947dc09410fb610a51,0x410fb043a5044e8340,0x1874a3ec80e946f8e9,0xc80294113a003a519e,0x489a10fa000a5044a,0x40294113a0489b28fa,0x4a09392a000a5044a8,0x8052933004814a4a41,0x140a51f73014a3ac30,0x40030294958a0528db,0x60a50519f41560a51f,0xbf05284acfa300a51e,0x12f3f825e517e82e08,0x410eb002014a43c14a,0x3089479ae945c809]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 134 197 [0xeb68190018e572d7e,0xc0c93bdb4e5745cdce,0xc065806512a76f5cbe,0x19c3a0669df5033094,0x440340033cefd52398,0xce35f7844627136e03,0xb5da7033837dc0d100,0x1a63a06916ec9ddd8d,0xa15e7f281a63a29b68,0xe019477b760354b606,0xd600d000cd13772819,0xc915bbb4a06b9dc0,0xc0368140d900d800cb,0x700d5050344ef9f036,0xec0cc3bbbd5d76ec0d,0xd80dc00d4080d21dba,0xaa4a281a667c0dc09d,0x378037415d81]) (by decide+kernel)
def stopd7_4:=stops 40 [0x15289b1528bb9928ab,0x2519e82e3f800d28eb,0x914c117d59694b3002,0x8118d843e860231b3e,0x7acb4e5ba298231b3e,0x5097f5a14439d69c7,0xeac3201fc02b5a3beb,0x3deb40347bd68010f,0x1c10feac3071fc1ab4,0xf5880e37eb0e347bd6,0xc4fd61d10f70d5871e,0x561c6780ac38df10b1,0x81809360d586024c80,0x86024b842c6023fab0,0x1043fab08041136015,0x208f301581044b842c,0x46936ac12208f7ac1d,0x42c11a3deb100]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 111 223 [0x89c52242bbcf9044a5,0xfcf9c7fae731c7c312,0xf73bb1f3275c7eeebb,0x4dde721ff87f5f5357,0x968d7dfe73e739ee11,0x8ac5e331cebdbef5f3,0x6249168c473d7ee3f3,0x371d89ad803477566c,0xf4e3d122e71e8e75b7,0x8fa5afa25c9dd42231,0x2e8967ae5fd42231e]) (by decide+kernel)
def stopd7_5:=stops 40 [0x42c11a3d8056046927,0xc21608f7015811a498,0x5c556047bccac08e70,0x5f000d58124e2ab023,0xbcf6ac084bcf70470a,0x90708bac08f3ac084,0x13bc00858233c05610,0x4b35002b024b40560a,0x45d62ceb09796f583a,0x778010b23c05610638,0x2087d023872f80562c,0x2087f1128c047f2d48,0x5046791290046f9128,0x29e7f0c1c29e7f0022,0x29e67901c29e6f8e08,0x44a409f829045f001c,0xf89063823f0011291e,0x4770c04b567d023892,0x1098208770c2130]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 156 247 [0x14ab8bbfb65b18f977,0xbbd6d22f31e8bb08d7,0x72d8974a6efde8eb0f,0xbd2d641f77a97f4bbd,0xb46bfbf1249ef9f2d4,0x6b99dd71fea9f4f548,0xf3ca52e47a242ebe79,0x31296bcc6a391e88bc,0x289ae00d19d7288fcd,0xcfac7cdbfce6088c7d,0xd5c01a33e7fc59f5d7,0xee1f3fab8b2e62fd9c,0x3b6c7f54ddb75cc226,0x69bbcd6ddaeebb6e7f,0xefbd6ef9dcfbf3f9cd,0]) (by decide+kernel)
def stopd7_6:=stops 40 [0x21304b0ed2442608ed,0xc301054a6505608be,0x5488c9ec082a445cf6,0x20a93d814169a3d810,0xa4d09020a9349a0828,0xc481054a62082a561,0x14082a4d798082a4e7,0x471610fa0008394ed,0xfc3010429fc10b68af,0xfa4010429be0821421,0x9ec010429de0821561,0x22be11c095e0010429,0xc8568ee10384579c6c,0xdf0ad043ba15a08778,0x1c7f068568ef8568d1,0x108719f087043f8642,0x822972fc30c05093a0,0x4578a0508df8411e5f,0x28473980508ef24b8,12]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 129 202 [0x95d97b7e8bed326dd7,0x625f593b1d3ecbcbbf,0xa1780903aecd69bec8,0x820c66083808309820,0x80d600963a08386536,0x4ee6120840e807c279,0x16bcaedb5dd0120042,0x62be7f3f141053bf3,0xc56f54d6f3410a1bc1,0x10b004f03e820e4feb,0x75f6cfebfbf35410a0,0x61a7e08502c74f75d3,0xdce5f6ecd287ddf821,0x430f4be5f66741082,0x3c8ba4c08480869dcd,0x43c0438f5db5]) (by decide+kernel)
def stopd7_7:=stops 40 [0xda34b08af050844cef,0x43e8bf4214bf500a11,0xf2fa11c5843e8bf610,0x13e10be09f085f8c09,0xa7f0609f2fc27cd17e,0x257c2085087f0c8410,0x2842fc604297c10a14,0x3e10a68bf085085f04,0x10a5f842a22bc80429,0x3c216215ec0214af0c,0x423e86424477000852,0xc6108ee1909e1f4186,0xfc006423b864288770,0x877c24410ef210821,0x1043b830e1043b8042,0x420910ee610821dd09,0x15e0211a3bc0420877,0x4b61]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 157 272 [0x12aeef7977080905a6,0xf76be7e6846bcc0358,0xc624177e75bdbec126,0x72251afd8d780d64b4,0x807c578c73dff16f90,0xd7b44803e3201f012c,0xc58807c77e602585ec,0xcca5cc7bf3f13b301a,0x3ef012c58d47322f0f,0x3109c45a45e3316f8f,0x4dc4824c2458e2b79a,0x1cce9180592daf317f,0x69ae31ca2de5717723,0xcda89abc9bea26c2de,0x78bec8c5c51aecb95b,0xc7d1fd94c6bcd6fa8d,0x4a0279ec]) (by decide+kernel)
def stopd7_8:=stops 40 [0x4b97fa2115e32308af,0x8ef15089f2971fe11,0x73108af0ab845f000d,0x9597d0844caf3108a,0x422be1462bd4422b61,0xef523045f822272fba,0x9f0414268fe0071a08,0x119e5040c11de20638,0x410fe183ad1fc0040c,0x3015a4e800eb4678eb,0xad1a4b8a02b4692e0c,0x823cbf0568264ef000,0x7d6889cbe140ad1bf6,0x1085f050842fc60509,0xbc305097e14268bf0a,0x217e3040cbe10309f2,0x81842f840c]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 144 288 [0x4862a90989c02782d7,0xfcfdca604a8f62e609,0xf62abdc1230812a039,0x2567b2f31be7730068,0x49c0490b4812c0268,0xa6f304b804b4165e66,0x49804946f252950b,0x5faee8a4a55be8b04a,0x9e7812f004f2bf9d76,0xf567f980a8025e2780,0x9fda3f74054330190e,0xd3b55727bb6e6ecfed,0x3f0faa8fe3984c734f,0x5f826027b6bd3e534b,0x130013102ed3babfaf,0xdbe753de035800d1dc,0x417e09980990bf9fcf,0x4d89fafc135013]) (by decide+kernel)
def stopd7_9:=stops 40 [0x32bca08195e20668bf,0x40c8f0c2065fb210,0x7d061968fa18cad1dc,0x821dc0065a3b865a78,0x95a087790b410fe296,0xee656821dc02d043bd,0x992bc05a347780b410,0xd17aa4a3fbab45bda0,0xbe001ad1de2ad13eba,0xcda2f6d09597c15768,0x7c384ec9fb41025789,0xb27c10bd843e869c11,0x70437c6401c6f0e16,0xfc01c68df803821bd0,0x4e81400dd3f03401c6,0xfd050045cfe0c30140,0x388010fe1350500]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 113 311 [0x13f9c57e02781767f2,0x3f3f900d62c406427e,0x1108c4a27158b7847f,0xad188ae4fb30adf5e,0xc5d34708dad1afaf31,0x5edf5ede916fafaf32,0x6ef1f328c7f671757f,0xcd3fee62cc04f0ddcc,0xde7efb8c4a2110fbdc,0x2799baefbedcf336bd,0x8625df9b9d713b6ba0,0xb946da75b406b0]) (by decide+kernel)
def stopd7_10:=stops 40 [0x82807f09a8280113c,0x140589e02802327f0a,0xa0a01fc0a00b69fdf0,0x43c65f8280b0d27820,0xdf050121fb0023cbf0,0x57a2ac0087d0a0500,0x69e017c34f00bf5ad8,0xd4017b087dc17c02fc,0xf06802f67dc017b087,0xb8f3c0087f0f38c807,0xf061e7807b8f3c0347,0xc217c2d610bf182d65,0xa0c2d65f8b59a2fc5a,0x43f8640787d061900f,0x16700af8311fc69e00,0x90bd1e31fe00f197e,0x700be15009f9900af8,0x2005197c15]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 62 316 [0xd96ff3df917769dda7,0x6e7afcffddced27825,0x9f708a6ef3967dddbb,0x8867eeafebdbc97f5f,0x9eea4422b523101ac0,0xef3f06e9c77e4138e6,0x75d56]) (by decide+kernel)
def stopd7_11:=stops 40 [0xf0004385550f3100b7,0x7ad7821c778f5821c7,0xb821c52f80021c63a8,0x8721c387a4be365045,0x4f061204393c0015e0,0x3a0438374fc180872c,0xe180873c4e830c0439,0x400c04390e043845cf,0x20087044784d410e3f,0x8e07043f80021c110f,0x821c113c1350438227,0xc2327f0a0821c7f067,0xb022784810e089e021,0x962780010e0887021c,0x1c87021c2da7f7c043,0x487900438d23c03e02,0x27820a0871fc0010e3,0x1c0010e348f021cb0d,0xe8d7821c7e800438d2,0x900439623a488021c8,0x9021c86]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 97 321 [0x81c02d9ddd9614fd6d,0x208da56eaebb57dc04,0x8bba531c09d4ad74ad,0x10d441118945db7024,0x2ef29ee112168d809a,0xbb51766245cb59774b,0x97a088c5c512229d38,0x89cf5c2231d76e7224,0xdc9118e7df91722eec,0xedaeafdc8222f5fb5]) (by decide+kernel)
def stopd7_12:=stops 40 [0xbe1660871de38e3cbf,0xcb0439627817a0871,0xa0872c475c021cb13c,0xb11c5f800439621a17,0x3f4704797e08364bf5,0x438df980871de08724,0x871fc003021c878a0,0xe0a33f892c717e156,0x54e0871fa6010e3dc1,0x34a00719e0027c719e,0x705099e00712999e,0x10e5486a80008721a,0x1c2aa67f40008721e0,0x763d638be1eb1c5f80,0x5f801c63e6794c98f9,0x19e00a6471be532142,0x1d2ed6bc715e00a647,0x714bf0038c74cf2a53,0x1b28e2dc70e297c38]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 127 338 [0xb9d08bae900b677773,0x174957ccb3efde5158,0x2168dbbee9fa524351,0x42485aef38f724fd09,0xdd2ee31af517114947,0xcfbe650577ee50d67d,0x96779ab45dc9bee977,0xcd5a59c8594b237680,0xbaaf795a0240df75c6,0x35dd777e8da3168f04,0x53cb3737eb80900456,0x375fbfbf7b7c625176,0x903805b06255d27f72,0x335c9dc9575980]) (by decide+kernel)
def stopd7_13:=stops 40 [0x54a38cf2054a38df,0x2551c10fe2551838fe,0x183859cfe004aa38cf,0x1c6859cf71c1059cfe,0x3859ccf0c3859cf7,0xfc3070509fc18238bf,0xfc3061471fc3828421,0x7c00614719e30a3821,0x5085f0c2842fc60c29,0x3c30c297e30a68bf18,0x1bc307523f800498e3,0xe787d061838fa18d07,0x3071bc307443f860,0x378a0e087f001838ce,0xc10df683821be40704,0x1b3843f800e0867801,0xc7043f833c7043f87,0xe683821bc382523f83,0xe0910f]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 113 356 [0x4ce0b415f2eef059c2,0x382d402d25705a805a,0x9fd20b600b5840d37f,0x657f6905b8aff520b6,0xd016c1bf5f382de02d,0xf6cfedcc16f016e016,0x8af76d4f76bedaf767,0x79d6f00f8af05c000f,0x809a4bee0b8003581f,0x41701b2416b01711d6,0xd0741730172017115a,0xb48e05c805d4b6d05,0x809a02ee02ec5a0b60,0x3ae9bafb4174017335,0xd2dcc1781d7777009a,0xd87920bd00bc8eb804,0xe809a39ffba0b]) (by decide+kernel)
def stopd7_14:=stops 40 [0x37c00e0867001c10de,0xc68cf0038d1bed071a,0x7c0141c67961c4f801,0x38df203961be4880e3,0xdd0e2dc80ea46fb620,0xe27c2cc715e0090e33,0xeb0678008d1c678d88,0xc00e586785e8e27c00,0x233c0361c6784d8e27,0xd0389f00c8719e0075,0x8df1c1d64f801c88cf,0x5e9078fe1b23f86683,0x4fcc1c578e485eae1c,0x30e33c0061c6f8a1c,0x7e0073c33c2ac717c0,0x81c5b8e0a32f870519,1]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 128 380 [0x7cfc4925ce8c49d36e,0x4ea76e79229efaf397,0xacc8daa4f76d8f9a25,0xbab5dde411ae9efcc1,0x6ecc229e49f9c235cd,0xd38d80b66602d84113,0x2f3c7ebd7755983461,0xcdc2d5db1f3cd3ddcf,0xf90d72cca27bf3013c,0x61156ef32cca62493e,0x2d1ccea6b97732948e,0x1c7bcbc944e2acca52,0x53cbbdb99c4845c4e9,16]) (by decide+kernel)
def stopd7_15:=stops 40 [0x7801c1ee67806038cf,0x1c6e8e08127c00e886,0xe39513a0072a375400,0xcf0058719ea4e00719,0xc67809038cf0038204,0x39519ea000e3354001,0xc00ef467801ca8cd00,0xc3bc00e33c00418e33,0x9e0070ab99e0074633,0xcfe003838ccfe80071,0x7c0010f49dc087a56c,0x95d0663d25f0f4ad99,0xa9045b855822f800f4,0xf6743011ec0893cbe2,0x12580893cbc18082e4,0x208bc251045f001848,0x41ba7600180962584a,0xc04990c044127d000,0x19b]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 157 401 [0x79c93c1931d275a1f3,0x49f74f375bde0ca0ee,0x275369ed4cd39f7a01,0x9037f2d12691659269,0x2b5beebe4f728f9900,0x2940248483537cadef,0xfe6dd28ad1045db7ba,0x49d4a14a44db052b16,0xdbde11422b6251389a,0xdf9a1148ad046def08,0xc4a04a34dae9fd4ed3,0x19ab63e79ce44ca459,0x37de25975a1cb316ad,0x7f331772ecfbddcf39,0xa7bf22ee73b8900903,0xcb64fabaeedabffb74,0x684bb2cb608da5a136,0x1b425d089]) (by decide+kernel)
def stopd7_16:=stops 40 [0xf0c0ff047d6a1808fe,0x1321828e08ee369045,0xbe0c31a024e830c05e,0x4990610301264096d4,0x95000c30127418602e,0xf06180a72540030c04,0x12a39104f0fa391045,0xf61809e4e4a800c04f,0xe7b0c041627b181808,0x27d000422e77080422,0x47e04b8c047f0c0445,0xe7d0c043667e0b88c0,0x8090e045f65f0c0417,0x951f8a06023f00081,0x30284ee003027cee18,0x12a4b140018092c00,0xb210fa0026a08ed003,0x104547ea80410fd042,0x50843bc004f843bc,0x50001044b4]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 115 429 [0x93c4a155ec229fd4ad,0x48ea20689fa16d967d,0xef4e4c1a8e56dfa7c2,0xb092eeb3668eb1cc14,0x4b927d216c4624aadb,0xa31cc8ab6e2451b88c,0x4cd5ad1d8e7263d046,0xe45353beec6524adb6,0xb523912369d6ac762d,0x8ca495a71f6e329211,0x5bb693749fd24e311b,0x26f29a8d86d929ee9e,0x6edb2521136bdbc8da,9]) (by decide+kernel)
def stopd7_17:=stops 40 [0x3e41043f800208a92d,0xc1f210be00e01044b8,0x13504112c00e021d,0x3c154089e02321087f,0x411dc0033c1044b03,0x8c9dc20108c9ec005,0x17210f6740821ec001,0x96044b001204112c04,0x4b6e5f6a0410fe000,0x1470410ee0ff0410fa,0xf020b1087b180410f6,0xfc0970410fe5b9045,0xcfa04106ccfc171041,0x3f000804110e04102f,0xe10ee041151f8a0104,0x4112c0014210ee0013,0x64fa000822a4b14000,0x2584812dd9f8156085,0xdc03e02589600f8481,0xf80951f80010b69]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 93 378 [0x24d629366b24da5dcd,0x3885b070c5e9165758,0x38a038c2e48a0e29e8,0xbbabae83563a0d61a8,0x1d071c0710f69d3d34,0x1c8085a071c29e81c5,0x2edbb41cb01ca01c90,0x6f05f077db53a75749,0x5ceafc1c801cc2e25d,0xd01cc1d37db41c9222,0x196b9d341ca01cd017,0x5f7e0e580bf00e300e,0x16d4e0e70b122ad4cb]) (by decide+kernel)
def stopd7_18:=stops 40 [0x1f012a4b1400f8092c,0x160468fe0012208cf0,0x12e08d1ee00a023497,0xd002011a41c25cd16e,0x778009f34778234a8f,0x5a00b023497000a134,0xc0011a5496a80008d2,0xc0041411dc2041411e,0x120469340012208d21,0x96f4bc004811a4b04,0x12c34960804b0d268,0x7208d1f88ae08d1fc0,0x1008d20c12e08d1ec2,0x10509a4b811a547e00,0x1a5496280008d25800,0xc1a8fe006bc11da001,0xef002fe08ef13f045f,0xef0008264cf0413288,0x942bcc140473e82808,0x141404768d2]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 145 462 [0xbeff39f8d7a2b4d16d,0x96721118947df97b1c,0x69d9ac48b8af67ed84,0x918d452251fdae9128,0x228db6133138847db2,0xf779cbd18911942947,0x6bdcc77611af294a5b,0x18d71f9d4bc77e1124,0x45afeb8ea5e3ae3e72,0x577ac5c9452242f384,0x892b455c528d71fefc,0xbb4635e636a04d4452,0xd1e3847d4f24cbe6eb,0x6cddeb6acb5df9c7b4,0x3d7404933eeada]) (by decide+kernel)
def stopd7_19:=stops 40 [0x37c802bc6fba2008f7,0x11ee4010519fda8802,0x506e5bba05e0f53040,0x3dd029c73807408e77,0x7680240962520015e3,0x4cbb2411e5d8a39204,0xf4f05c96ae8f16a48e,0x48125800f123b4f5e2,0x249401205b92c00326,0x68024082e52500e890,0x24810479f200902bc8,0x290c209024c4904797,0xa491c9823e40062409,0xd24084bcfc004813c4,0x5e801048121a12a08b,0xfced2ab0008ed2ab04,0xae08feb8208bf00096,0x395e3da08af0071e57,0x10e]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 90 386 [0xa0f7aa7d7be79c7f52,0xe6455ae3157322ad07,0x7a4af2eb5c7eeedd7a,0xae0f500f480f515e50,0xbda71d5707a4b5d96d,0xb57977e0f596941ea2,0xf780f706c1ed2507b0,0x8941f101ef37e0f800,0xaeeb283e403e05707c,0xf99283e203bc6fddb,0xffed07c807cc077cae,0x4e97734de6]) (by decide+kernel)
def stopd7_20:=stops 40 [0x9609625817a19608fc,0x1822f403804b12c001,0x5825e7e04b82587eae,0xe54117a00402588682,0x24593b4e540023b4,0x811aeb8a37ae2822bc,0x10090708b6c08f314d,0x50233c004d8233c036,0x3fc11f4183fc11e603,0xf06b87f823893e971c,0xc320473925b22bc502,0x37da04797e0340233c,0x2111fce5c116e29a02,0xf3f8476715e00474af,0x11e7b91e822fd30208,0x11e778208fe47b8804,0x11e5f0208f9c778004,0x3908f2fc23d484bf4c,0x23c364bf8]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 79 338 [0x3b07d007800fbb75d2,0xd76b9ffba0f09283e8,0x3f003ee03ec03ea6a1,0x156fadd61fd7ced730,0xae76ebe71edb64b51a,0xbfdd60fc9df683f267,0x7cbb07e8dfe60f59af,0x7f007ecf6d283f45,0xfb287d07f807f407b,0x1ff01ed3307ec765e5,0]) (by decide+kernel)
def stopd7_21:=stops 40 [0x3cb723d1fc8f423cbf,0x8008f2fc23f916e202,0x11da11f38af0011e57,0x2487aae0538ed00b8,0x7000921da092723d44,0x1ea1825cb70c12e08f,0x20e18105f9e6185c41,0x22bcc4c0473800c201,0xf0423e5f025c92bce0,0xe33c00a0467801408d,0xe193e2810e19be2814,0xa0d927c5020d937c50,0xa0b7046f8a0423e6f0,0x9e28e0233c51c046f8,0xcef0c0951fa2811569,0x92d0018284ef001827,0xaf001812a4b54000c0,0x172c115e082b4]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 226 508 [0xc2003df477e59f4732,0x2097b08042f2e61765,0x7d2080c0808f8d7f29,0x4df7fbdd291d3b29bf,0x41021d9255d04086b9,0x1bf0814dfbc4d24a59,0x8a92baa29081cf6103,0x208022d1081c08144,0x2043a35dda67a4209,0x42ef5b420c020b020a,0x7c90d3a29b30f0834f,0xb341692aad729bf7aa,0x25342c20e0be79f2aa,0x2bcfd24adaf2094905,0x44d729bf658420041e,0x6ecde79a0749453b08,0x2427a05493d3b2f71d,0x70850a8bb2f9842604,0x76e639842420349351,0xc085808544fcf84226,0x968dfbedd843017085,0x21933d7e40283d1fa4,0x4421b02140213021a0,0xe843e043c043a04384,0xcf4f549261101ae537,0x1411081cf841c7797e,0x962c222001a3bce49c,0xa4c9a088c0e7f30820,0x220bbe6104800d1de6,0x20f020a25f66a7aa42,0xbd4db353d525dc2240,0x30e892b28210020b25,0x2508]) (by decide+kernel)
def stopd7_22:=stops 40 [0xb04772e68deb9a08af,0x9045f055829c77000a,0x654119eb9e08be39,0x4a47f0049657c1d8fe,0xb18163047b005d12bd,0x300828cf6163041627,0x10519dc082c428cf6,0x8bf2591fc112c97e0,0x5b803008ef40089f40,0x64b73008964f73107a,0x84008d7308011ee609,0xc0180473980449a6b9,0x70116e085bcbe4211f,0xd600951da00108999f,0xf0055e08ed0054e08e,0x8deba608af0056208c,0x17547f04baa5fae9]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 148 400 [0x609821edf5d2743aed,0xe60db7419f03da0cf8,0xb65fdfdf65eba6b61e,0x701ac4c2250bdd97fb,0xbe844e1b57bf0898b1,0x242d0452045067edde,0xff0458045604547b99,0x6d089c37ec22d3d4f2,0x5c7a5eef5efeea5e1d,0xea11781069a84bed84,0xf72e1189e2fcc2303b,0x11999bbd7d08c896e,0xe4490741178117011a,0x6be846e6a11b011a9e,0xa584bfc6a55b8d2415,0x2c3deda708c808e0f4,0x8b414ad3075b5d77,0x17bbb5ed08e]) (by decide+kernel)
def stopd7_23:=stops 40 [0xa3b575c117c8b608af,0xaf97e0025c119e0a22,0x73608be0012e4784b9,0x820bf3e9764105f9f4,0x414287801013e679cd,0x243c0080a133c0080,0xa43540010090d0020b,0x38010106090f002012,0x1fc10ed97bd0008048,0xc112d97e10e08be407,0x13e578005c0ed25b1f,0x4f95ea0104f9da34a,0xaf09f8c57a809f2b54,0xb15e34a0951dbd027c,0xe823b40044823b8694,0xd823ac020c823ac01c,0x2532bc020e8239c020,0x1064ab500894ced0a1,0x20d9560]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 172 404 [0xdd011c85c557277bbb,0xfa00f100e880e380,0x476040c19d4102811d,0x81c08f00748cfaeb8,0x5f8dd708f808f408ec,0x8023f01d301c801bb0,0x8e40900ca93fb7c20,0x2b36eceb83c637c93a,0x41203a8039203780bf,0x4101e72be648504780,0xa08e843a824201d502,0x500de8121811f95c92,0xa1c12100f200eb00e,0xeb80e580df15e5942,0x8a1ef4122010580f28,0x230e6fe7c23d03eb84,0x1238113812215c58a1,0xe5dd092809240920d6,0xbaf139da5f5ddbaed7,0xddef0930ee1092cb6b,0x24e0212696bb4a0d55,0x730070807006f41a8,0xe57844420d5683b00b,0x9e3b6ba4da7faee847,0xedd36b84dae53df684,0xf2d0f7740482d092ce,0xb96d92a80343824]) (by decide+kernel)
def stopd7_24:=stops 40 [0xda0102411de01074a7,0x5785084095e0828551,0x8ef0039208ed0a154,0x60477a82c08ed00236,0x20813b402ed823b7a1,0x400ed95ea24023b540,0xda0010ed9daa012a3b,0xda007bc11daa000ed9,0x8ba0952580031551,0x30904768008904a92c,0x146547684182547680,0xe0838d51dbd012a3b4,0x8257804212bc041f95,0xfe08ed00085bcee010,0xb808ef0008c04ed005,0x7808432bc05c047380,0x4ed008be08ed0108a5,0xcf95e0101caf000977,0x43823bc01]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 129 576 [0x70930ee88d17adfafe,0xaab6d0934ef6ba70d5,0xaab30f7b492f5bfdca,0x2abb7cbcb425d01242,0xa2e5955402481b6d6f,0xa2824f2d0f7b4a9a0d,0x3685bd7e5712deeab2,0x2ad95d093c7ff6cbd9,0xca8a7482510250052a,0xa5353ad3d14f412915,0x5ed9641c3eb6380925,0x94b41ee452d7ae94d5,0x6c82503d6ffab9494e,0x5254b0b7fcc4d5a812,0xb680907784a604a27a,0x34a3a0120b5ceb]) (by decide+kernel)
def stopd7_25:=stops 40 [0x83e08ed0010e08ee,0xde0211caf0060608ed,0x23bc012d95e00112d9,0x23b40182823b400b98,0xbbe479822b2cc012b8,0x60c94a70020c8cc700,0x12c6f8491bd784813e,0xa4843ac5248043ea,0x61493ac3081493cc,0xc8f0020524cf84d1fc,0x46123d184813e0178,0xf3a1204f801064e638,0x95e36a5021dc00e848,0xa94e36a146578da84c,0x1ae2f450c804378c0d,0x327e60a195ebca3f8a,0x17c67800cf7c768a14,0x5e7345b8009]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 43 421 [0xc04800482d2ee5dc9d,0x4a4009037c2481bf5,0x6a40da125066f8492,0x2a012a1e9a6141aa1d,0x508a6af373f82543c1,0x173b4]) (by decide+kernel)
def stopd7_26:=stops 40 [0x72be3b40087c6907,0x39c004cbe33f83e2f4,0x93e4c4e8ca15e60a3e,0xbe2f400624f9290c20,0x2f495e004127c8684a,0xc21f20e0173e3b40,0x527c00a7c679c7c578,0x84f2ac51c7c678a5e,0x15e017b4a700bd6558,0x707c76a84632b4e8cb,0x73c91d6a0b3e3b40,0xf802f791e008e4418e,0x43b996c087705a842,0xc865caf01b021ddb11,0x8578019723c65d115e,0xa731b0a7d81465768d,0x1043bb615995db02c4,0x1b2]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 56 597 [0x18847368a1363db6e7,0x65afd16d189c462112,0xc734534ce86db43696,0x9a609a19fafcd1cd9,0x9d2d9d34c6966]) (by decide+kernel)
def stopd7_27:=stops 40 [0x5c16a10aed816a10ee,0x21dcd36043b865c21,0xe123295fb0214afd95,0xb0af8432e57a33c22b,0x51d85385a87295e2f3,0x2be157615fb214ca78,0x5a95fb215cab0b5465,0x60fb08f307d857a338,0xaf5016a5785a8cb91e,0x6a5785ac2c95e16bc0,0x5aac2bc905a95ea5e1,0x91e16b48af6c16a578,0x65caf85b1972bc405a,0x29dd6c29f66e2b8734,0x7ec70576cbc57ec0b9,0xd857b611b0e70bdd85,0xd5b0af09b]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 115 602 [0x4c03e2be3ba69ae99d,0x8ee84be59007c57b27,0xa9e0208698bc85ae3f,0x5474f34b304d010435,0x638473ae45f5cd8ee8,0xcf7308c7189bac7d35,0x293b5ed0da133b5013,0x7ae174b3dc8a24dfaf,0x3945e331af995b1fcc,0xc4d95a26807c1804f2,0xd4a3ecd389a9136532,0x898626]) (by decide+kernel)
def stopd7_28:=stops 40 [0x52b83ff6157b031cae,0xb04acaed8156576c2b,0x86f6c0bf2af609795d,0x41cb7107dc5f341070,0xf883b82f841ef13ee8,0x3ed840839ae17a20e4,0x1c9fd420e4f84d8839,0x20e5b88385197da04,0xc74a10ae0016a10ee3,0xee3a53457001140d20,0x5e33c03aa07380a1b8,0x611410700e281dc028,0x355033c004dd033c03,0x9e6195039d1a5915e0,0x519dc011a4af01a281,0x4e208f006281ce0280,0x22820e00405a99e7,0xb55457f4]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 54 607 [0x35f591b4e6fbffe6fb,0x4f0e69c2bfceb9d69f,0xc522b13344d9cc6ba1,0x6d307b9823e1894739,0x2d20893b55ecc2608]) (by decide+kernel)
def stopd7_29:=stops 40 [0x3b7a05a95e16b18af,0x2e95e0022681dca245,0x2e5039c05016f3b804,0xc0043d03b8042f95e0,0x96d0c274a57805312b,0x220c700be257934863,0x2fa91e017cc8f004d,0xc8f0055253954902dc,0xa09333c02fc95c017d,0x5fb29c00846b33c06,0xe863285f0c2810a7f0,0x9dc3039511dc305e4b,0x5911dc33817c006072,0x8616787d061858fa18,0x4be185a21dc318163b,0x4c99c3026511dc3073,0x4a15c2ea5111dc0060,0x30a7a3b85d]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 66 605 [0xda1eee9504cc37e52,0x7ffe3579f84ce04426,0x3df56c7010435b5ebf,0xe13400208e980411d3,0x4d6609a052e82690cd,0x426a1e1ab6bdbba09a,0x3f7dbc536d7fe6b4db,0x37871c26c026b03cfe,0x284da]) (by decide+kernel)
def stopd7_30:=stops 40 [0x41861444950cd050ee,0xc281d6770c2889e25,0xa860c397c18634289d,0x800c28f12a00186144,0x4ae5030a1dc6061439,0x86103d8812797c507d,0x7c303e4be1842f1bce,0xc20990c2012f894481,0x64413ad43081bc19b0,0x574be18c88444b830c,0xc207b061841127430,0xe96a0093caf8651fcc,0x3ba13d2ddd6429dd06,0x4a70b90dd2d403a187,0xc4f6f13f92f15f902e,0x82f82ec915e0065e33,0x82fb2382b8f382f0f3,0x9eb]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 90 622 [0x9962110e7116390abf,0xe2bc22657a88526f28,0xebe38b14d994da1403,0x552ead76d1329955f1,0xeaef0f8fbbacaecd1c,0xd7ac4750892fdbebd5,0x68c11d48c298d49ef1,0x5e1122682252ca1122,0xb96c9cac4ecb284463,0x23ad394]) (by decide+kernel)
def stopd7_31:=stops 40 [0x2895f0ce3f8018e0ee,0xfc817a5785e9e2f401,0xb4f070ac3f44f42f49,0x9e3cc2ed615e00f2c3,0xc1fe5d9e0c72f8310c,0xe18f1d49e6bfa78af3,0x463f9e1f1a87e91f8f,0xf07099e7838511fa8,0x5c800e123c007093e0,0x63c78866c78f33c412,0x426cf17ad841e3d433,0xa91dba8f17a01b1e3b,0xc7bc1e628e78af007,0xe2b4f07f9727831cbc,0x66478f93c29a5e8a39,0xdac191e3b591e787c8,0x6478ed647a21]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 92 629 [0xd28ba1138ca4655679,0xf5ef5dffbae2eae8c5,0x27811faffbc3997bb,0xfacb9cebb93ddaeeee,0x228efcb5cd70e9fd53,0xee1c83d7d4223128d7,0xf72fbd6f357bd77e11,0xcf55f7fecc55c500f8,0x15e3a7fb907b5a3f33,0x5718ba01f]) (by decide+kernel)
def stopd7_32:=stops 40 [0x3c88f9d078bd3de8bd,0xa00f223b4f22787c86,0xe1f219a1e3e4f07597,0xc7aa1f245a78bd6879,0xcc3083c799ea8f0f90,0x78eb0018f1f618f723,0xf3c3ac31e9c75800c,0x4b73078b73cf271d60,0xd1811fcf114976782c,0x1e33cf05f9762e278b,0xd0120f1daa0f17a004,0xa3b401e5476a80078e,0xf1ea18864f1e200f7,0xc9e3b4d84f17a4322,0x3cbfe76a9a9e2f401,0xd0c78ea4f15fd3c568,0x18f0a99f2788fcb]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 130 641 [0xf362fb310fe7ebf16d,0x3fb63844621ed74c43,0x9df8bad7b47e3fd77e,0x96718f5edefc3db2f7,0xdf5af1f0f1ca39a8d7,0x11ae91248c735e2ec3,0x920a1b65ac7391cfc,0x912490db5ee2e807c0,0xac6e21ed269af9b462,0xf20faeff35c3a7f528,0x119631ee51ae41ca3b,0xbd7d847b8720f5f58e,0x403e202aae01f0fcd7,0xfdd571ffb36]) (by decide+kernel)
def stopd7_33:=stops 40 [0x607854ced3c2a6f0f9,0x7854ced3c2a710ed,0x13f508cf17a78774bd,0x7c863c3e27c9e0e11f,0x5e803c3e2769e1f178,0xf0f90c78eacf93d0d2,0x9fa78385804fd3c756,0x27c9e86b2f4f0708ee,0x27e9e0e1787c863c1c,0x26e9e0e1887eb03c1c,0xc78803c1c266803c1c,0x18f1f218f723c43083,0x431e9c74800c78e900,0x8e90079e1d200f3c3e,0x3c1625a983c5a9e793,0xed3c4525c806078ed,0x82fcb91813c5e803d1,0xda38278bd0020f19a7,0xf29c9]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 163 658 [0xb5dd8e14a04e9abba6,0x279ada14a84eaeed,0x852e0fe7ebf5fba14b,0xb0a58dffb377013c5f,0xf0f6cfdd30530071f9,0x7e3fb63ba14c014b8b,0x278e9c485323a3fd7,0x470a58d6bd776defde,0x385383a14d814d0f75,0x95de3f7ea1e14e9dc,0x23d736eb9d0a68b7bc,0x4f814f0ebad812804c,0xa840a800a700a6c361,0x580a8cdf98385447b0,0x18efdd05340530570a,0xa980a6c0a940a90aeb,0xe14e0ec7743c70a880,0x153814e8afb94bac78,0xa848f1ed3070a9cb4c,0x2a92bac42a8250aa00,0xb42ab004c02a202aa0,0xb028d776d01240a8c2,10]) (by decide+kernel)
def stopd7_34:=stops 40 [0x794dced1c10078ed,0x10678ed0078774ed,0x3b7a003c76803d18ed,0x625a980dd2d401e0e3,0x1ba6686e85f9721ba1,0x90274e7186165b8010,0x303ccee10303ccf66d,0x66c31230c13630f300,0x95e20dacb786d1fc00,0x8c873b60bb2bc01b5,0xb61027a6b84de42bdb,0x806c20620e13627a4f,0x215f0de3f8009b1867,0xe0350c33f509e93fab,0x395c17748afc9e291c,0x670e237e40ff2af206,0xc85d4af8731bc31b49,0xc3241f6]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 94 684 [0x4a14db1dc7188f44ad,0x92bf0f6f4404c0aba0,0x4957748395a7176225,0xb66163da0260b1a890,0xc22e124e1211208947,0x2398c65d721c82112c,0xba48c4e2ed2b1088c4,0x9b4239a641dd0e1148,0xfb08f7788a11ef0f74,0xa6ab65dbcded0ba8f2,0x6fd]) (by decide+kernel)
def stopd7_35:=stops 40 [0x29a57c3a8fe305dcbe,0x618c92b0030534cfc8,0x590db95e6063239c00,0x3e8609b97ca06323b,0xc980ae1981e1f41866,0xfe2ea2a657801980ee,0xec30ba9770f23fc3b8,0x304be002ea578babc2,0x2bc30cd07d8f08fe30,0xc3112560066833f268,0xc69013a4436e57800,0x59f6a663f8c1f32f83,0x61cfec8d2a19e18607,0x57cbe199857cfe1998,0x8cccf0fa0c3331f430,0x2ec31949766530f65f,0x64a856e77994bc]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 114 697 [0x2f00f8019014500f82,0x69be3d71596a15d26d,0x5b0b294df1dca42665,0x67e62f6608ca48a569,0xca3b7c7f4236cb4f30,0xf4931d3d3da3f5f8f,0xc22dfe5fcfe924c43f,0x3536d7f452de1b6df1,0x1df26dcd7e41c7f413,0xea6b24221c6271f423,0x452de126f53aa3e71d,0xf76bebc7f413a8447f,0x3215fb8b6c56]) (by decide+kernel)
def stopd7_36:=stops 40 [0x618becb30c2e230f3,0x60030c2c9d000c2062,0xac00618592a0c3151f,0xd4000c312b00186484,0x619e92b001862a4a,0x7d00061891861f52ac,0xab0030b3c4a8319595,0xc6429ccade156f07d4,0x29c01818739813d2dc,0x45cc70084a47e40b1,0x2ea8ef012045cef002,0x47802b72bd80c7f002,0xa3215f908a4ab0036e,0x532bf211f95f91515e,0x1b72bcdb454caf46d1,0x3ee42bd1b42ecaf153,0xbd1bcadcaf603c857c,0x1921fcaf0bb2b72]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 132 431 [0x4050a058217b20a102,0x58a058805860584054,0x20b1cd42c623a2d518,0x88e16481640400b1bf,0xa110b040b300b2c0b2,0x2ca01b502c202cd2b8,0x302cf02cd028602ce0,0xae0db016881c2d002c,0x70b4c0b480b100058,0x8a050e0596057e05a8,0x3c70e8c5054c059805,0x538135060a7cb0e136,0x5ac037005aa7b99821,0x54f42d63dcc216b9e8,0x808227c70b5c06e40b,0x3e3dd6d0da68e10f6,0x52f8e16c16853c0410,0x1c0492d8f698bc2d90,0x142d83bc734041338f,0x1cd7e02091ed]) (by decide+kernel)
def stopd7_37:=stops 40 [0x57e48812bd1bc6dcaf,0xe42bcdb42ecafc9106,0xf92214af289c847944,0x8257a13e42bf244395,0x70bb2bc2ec6dc8fc84,0x85dc62bc2ec904af42,0x2bc405d91e85217657,0x46dcafc8c0e57e4605,0x2e390af6071b72bd81,0x25f640bf2af20d995e,0x2061643a2247f188e,0x40c43c00819210f0,0x67a43c00818a90f50,0x7d48f00202eccf002,0x181b65f740020620e2,0x50a3f8c0892f86fc7f,0x11b18592e003381dc,0xc2c132870]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 152 730 [0x3f72097cd745e633b3,0x8e110fef2e3e641f2e,0x4369a38c485ce3944d,0xbdcc1f1ca32c04135b,0x652ccbee02081ed20d,0x4a291cda252c3f7288,0xc8472f34bcd08b455a,0x3949aa5f71c03e0380,0x54957cd2ba96a92a4b,0x231be9228a5559914a,0x4a84d74ba8a52cfa95,0x5272a662529002c115,0x95e0f28b465d7cf3f5,0x240492dda4318c9ccb,0x413c99d5ab129db6dc,0x720954901047401600,0x14775df1e8d7a94c]) (by decide+kernel)
def stopd7_38:=stops 40 [0x3b8616f477281858ee,0xa95c30b463b8604196,0xb0719ddd06163b8b0f,0x3036cee503241da30,0x3b800df95ea02ecaf0,0x2bc00c3093ac00c089,0x304ee0bb545780285,0x784af00307dceb003,0xdc02e0c39c029e95e0,0x12bc029f95e0060439,0x305cceee8176578024,0x995c4595e014ecaf00,0xcd0c8421be65711a57,0xe0223c21de19f9821f,0x6795e19e18e5f4488f,0xc498fe19e18e5e0a38,0xef0085647801019e67,0x282a8ef0028320]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 117 448 [0x51bc2f402e502ca0ad,0x817b1685cc0596182f,0x2cc2385e61a17c017b,0x7a1668108b7da64d28,0x83d0b388f685ce05f2,0x817c8024817481b42e,0x28b2d0ba88fdfc167,0xe2b650a30b42eb02d0,0x4f43da176000b00209,0x685dc07d0b486f0bb,0xd33cbf0bd46f0ca17a,0x55c05ee182f602ef02,0x35ed0be00b800abc08,0x1790178897505e037c,0xbcd4e5ea9d179a01f0,0x2fa3dcf3f4befd84be,0x2fa3d070c0ff67ef8]) (by decide+kernel)
def stopd7_39:=stops 40 [0xd2bc01b795a20dbcb5,0xc12d0af0075a56803a,0x86c8f21b684fa168de,0x3685a4790dc4a93e00,0x77aa08de00408c98e4,0x3f8011954778090232,0x60d23c030595f12e,0xca540897061960877,0x2021de186c88044b83,0x43f830c53421de187,0x477861916843bc30f3,0x30795f1323f861845,0xc30c534af0c322f2bc,0xcc8f0c3cc5fb24732b,0xc3545786184095e011,0x875c4d8fe65a88bd0,0xb220877f0085f80123,0x20511044b8]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 72 763 [0x2f73f7ddfdf77ee112,0x2897a49cd1144bdcfd,0x8a774b1ee431f73ee1,0x27ff5e69b95d36bf31,0xc84b687b53dd2afaf,0xdefbb4c1c39983e978,0x32fcdb5ce98]) (by decide+kernel)
def stopd7_40:=stops 40 [0xe53d043bca6044112e,0xbf281d610efd05021d,0x810ef299821fc30e10,0xc2087d14085087f282,0xe54410ee179085f07d,0xfb2c10fa001ca10ee0,0x54089d07d9444112a0,0x254003eca044a83eca,0x28246112a28246882,0x10fae010be0872c5f0,0x10ee2c22210fa1f92c,0x82443b981608771644,0x82651043b8734217c5,0x8a197a23b8004c8433,0xdc53d043b8a222b93b,0xbe281d610eed05021,0x2810ee305021cc30e1,0x4a66210fe611085f28,0x92843b8cc4217c2]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 95 294 [0xfb05bd3afcd6f4e1cd,0xa18215e0248e927af6,0xc8699c182868608579,0x860c6ae9ae99c68a02,0x3b6d7c714d34776be3,0x49aa33abdbcdaf35d7,0x1a631a635d35d0c1c7,0x43061cbf4f5e2b7a73,0x70c46badf5e2b7a71,0xffdd2753db2c3]) (by decide+kernel)
def stopd7_41:=stops 40 [0x7ec2610be001fa10ce,0xe01fc430043f857421,0xfa21005ec22744069,0xfe2013e10fe202f61,0x3e88401c111e202d61,0x8570c4842f91d4804,0xe010fe2010e58fe189,0x8843e8816111089d10,0xa10be20591044b8808,0x10bc10de744021ecc2,0x8976a2010de201085f,0x17c4057421fcc88048,0x5c217c608043d85742,0x135a208771d7842f98,0x867807410e7477085f,0xc3257985842dc05e0,0x1e610ee101e610f60,0x4d8433c0361011070,0x1a9a0437c0]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 45 776 [0x6bd7e01f0f8564c4bf,0x6010474d99d089b70c,0x5f946bccef7ca65f9a,0xa9b5e6d79a71d67ebf,0xebb7fe56c39b]) (by decide+kernel)
def stopd7_42:=stops 40 [0x780479087780d410cf,0x85fc80910ef6465e5,0x534219e2ee10be177,0xfa86410ed30c821ce0,0x9b842fc019795f13a3,0x8aef0043e806008778,0xb009b843fb023d843e,0x42fc060087709b842f,0xd010cf0c1085f0608,0xe1f3085fb43b108770,0x1dd98ecc21fc3e610b,0xb1a9cd502274c37502,0x1fc2be10bfcc76a10f,0x1f43539821f43d7982,0x1fd9861c21fd98ed42,0x439c57c217d9857c2,0x8e210be091151de00c,0x1058221c0040d599e,0]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 86 770 [0x90af09bed7ca6cd765,0x61810a01f001f1601,0x5b6f76e8d0e2b7861a,0x37861037cb2bb54ee5,0xf9fafe7edf6cadf3f3,0x7ba1feb78adedfefd6,0x30f030e2bdbebe3b7b,0xc3caf0c38376c3100,0x574311030703babfaf,0x31313aa0ff0624675e,0x803170316031503140,0xa1a831]) (by decide+kernel)
def stopd7_43:=stops 40 [0x40443c00890110f,0x23d0443c00808a90f5,0x62843f3a0010110700,0xf0db085f06d842fc00,0x9f2bc224217c11210b,0x870877199960877008,0xab2c10ee3332c57800,0xab9010ef0011874ef1,0x6ac204af1ab08a8ef1,0x8ef1ab54578061d2bc,0x89580e010ef0010e5,0x3bc0088843ac016111,0xc112e2de821dea0b04,0x877000872c77000872,0x254007e4b044a80700,0x11b2c112e00584442,0xb043b801609908870,0x832c10ee2de821dca,0x3bba160877160918ee,0xb040e3]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 112 767 [0x37ecb0c64326f59957,0xb0c640c680c5c4d6a5,0x9ad06241470c6c372a,0x630470c70f4dca00b0,0xcb6d76ddb69ae863a0,0xd6674daff660c440c0,0xadfb6bda67431e2bdd,0xa8d34d86d73a686247,0x9a69baf6f340491d4f,0xa15e6b799d0c4c73b6,0x6d33a6862a062c4a18,0xdbcd0c5c0c7c4d29d3,0xa886403b110c6033ab,0x1d35095edd]) (by decide+kernel)
def stopd7_44:=stops 40 [0x18a10ee0062e10eb,0x7a89010ed0018a10ec,0xef0114257c8081c67,0xeb001b610ee001b61,0x421de0228caf003de1,0xd51de0022421dc0022,0x60843bc045295e1038,0x2e0439c0060843b800,0xc00b9843b8045395e0,0xc3081ad3cc012b843b,0xc0081ad33c0061ad3a,0x4f8061f23c015e8831,0x6a0a733e2a47fd457e,0x23e99e003080a740c0,0x874b82e9d074966004,0x94ee872cb51cb585c,0xba5cba0e91cb3ccc0d,0x62e9d0748e59e23964,0xe94c4ba7c074a]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 70 450 [0x78431901cc0bd6f35d,0x50c6835df6db63cb6d,0x40c78b6d9431f01cd2,0x6f6f95d0c840c6c0c8,0x2fa18e819001c31c3d,0xe60c88ef15ff86443b,0xf5af84d1e1d3d5dcb1,0x1919a8646583232b8f,0x64a583242d1e01d0]) (by decide+kernel)
def stopd7_45:=stops 40 [0x18ab3ac3a4685034eb,0x956603a4684e30e91a,0x28ff15a2b2558598ac,0x9e1eb789f00c4257aa,0x8cf003a248ed01f2f1,0x1c1dc1eae0be001ea4,0x76806232be2bc7f01f,0x3f800f55867801d158,0x4551daa000e89db162,0xf301dc003d5919e007,0x57806252bd51c7f01,0xf5446780f9a0cf2c1d,0x4e57aa48ff1663f800,0xdaa8ef01205b4ef00c,0x3d5819e018a4af002,0x7a99e003d6419e0,0x3d7d19e003d5519ea,0x7ac633c007a84199e0,0]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 93 806 [0xaf8c4c01d04622ff66,0x89bcdd34236e7c8d2,0xc2249ed08fb3f9f16d,0xbad7436873b6bf08e7,0xb4508db6c22de428be,0xd1423df3e4e9a11cc5,0x7f5a1f5daaf50a1e1c,0x4dfe36d14220248568,0x107f5b69c73f0a]) (by decide+kernel)
def stopd7_46:=stops 40 [0x6d9dca3e483b58ac7f,0x8b52bd41db95e03e0,0xf01f0304ee00c56578,0x873b8045c95e022dca,0xb78c57808bb2bc07c0,0x800410198e022f4af3,0x18b4af54b1fc665c17,0x41641de00408298e0,0xc031795e0041551de0,0xc0048c834878063123,0x67aa68fe00244d2a43,0xfc7f091705f0009124,0x3309133c0048ac33e2,0xd99e8621225367b806,0x1fc0048b233c004894,0x2258cf0012288cf8c1,0x6419e00244204cf001,0x5519ea0004899e0024,36]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 80 813 [0x85b450da2da4285bc5,0x208eda6907d769c5bc,0x556823df3e4ecb2c60,0x88aab567c62284852,0xf2f6aad7bd8fef7eed,0xfdfbf04482259847d9,0x4624315a68b32f6b2c,0x156baf73f91]) (by decide+kernel)
def stopd7_47:=stops 40 [0x24420ccf00123e8cf,0xc004899e00246319e0,0xde5911a3bf81a2fe30,0x8bf281d668efd050d1,0xbc68cf2180d1fc2ba6,0x8246907095345b80,0xc21c1a3d801869a3bc,0xfc00858690700e0d1d,0x9a3f8060347789b9a2,0xa0d19e0301a3bb009b,0x8fe00418e3e668bf01,0x1058d20e00431a98e,0x241a41c00834102838,0xd2a41d400106907002,0x9a41c008f469070020,0x5f80106a320e004041,0x46295e018dcaf08934,0x23658d24e0381a3bc0,0xb7a3477a82c68ef00]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 106 828 [0xfa3efcb5f85973f0b9,0xe59f582adbb175e7cb,0x26e6121611582abfb3,0xcb05047c11f76249c2,0x80401bc52f8adedf1f,0x925131fd95babd95ba,0x50a291bcfae5401f11,0xa452f145d928ac54b8,0xef564a5ca804124a4b,0x2db69785f67da3970b,0xa2a9989a3e751ae592,0x78e7115ce974]) (by decide+kernel)
def stopd7_48:=stops 40 [0x7000db3477a89068ed,0x7800893477800db347,0x7000c13477000c1347,0xae7466a5380087347,0x18e3e87d84297e66ae,0xa57e8281ca77c648ff,0x1792bc5e5115e2f216,0x201ca88ef1798857b0,0x52bcc07294fa0394af,0xcd1ecaa43ecb38cb0e,0x61f7a0a1df19e50af8,0x785daa78fe603eca1c,0x71c688fe00ee4af3b9,0x8ceb98246559828246,0xfca19e2ffc0bf00184,0x3f5512fc024095e004,0x2fc46f817e004fc8f1,0x370]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 116 824 [0x473d8fe20d18582885,0x92d0cec0d200d34143,0xcf41434a1bc33c034,0x58f3434c050cf80d2c,0xee6af01ac00f86a937,0x99a24041158f9d79b3,0xd3c31a1a707fcfdf7,0xd383f809e5675eecaa,0x2786306d0d3c304d0,0x9a7ebee6af669ce3ba,0xcd2cc18e1a81de1a81,0xce3fe16df4d984bfd1,0xa2666f8040152a0d44,0x9f825fe3730100f06,0xd4c09a341a9]) (by decide+kernel)
def stopd7_49:=stops 40 [0x8a347fe110af61c0af,0xcb5e27dd162dcb6e2f,0xfcb382f920c7f6391f,0xfa8b13e4c23f962612,0x44778c8962bc4b4b15,0x7a2a23f961512fc316,0x7c28b13e59217ab8b1,0x82c578e9962bcb0559,0x99f1a613257982c539,0xcf3af0992bc031d84c,0x2bd80e695e00734264,0x44579009944678e6c4,0x264a7c013288ef8d5,0x908133c9b4004c99c6,0x64cf00132102670009,0x50e700132a8cf50002,0x1820]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 97 852 [0x6d79b2eb6bb2daee6d,0x8c5f2bae99c3f75d5e,0x232a66cfb9df441294,0xdf729b58e7ef5cb6b4,0x5a6eb48848dad221b4,0x398ae2a97acd49277d,0xb918c0320bf377bbaa,0xe9613044d8f298d1f,0x725002c5b1dc1ee032,0x6b367]) (by decide+kernel)
def stopd7_50:=stops 40 [0x2dc770063d2be35c7f,0x745111ce00a6e3b8a2,0x2bc014bc67807450e7,0xc031f95f1b23f95594,0x6c7f3bb2857941c72b,0x9c0147077006412be3,0x3747f48528579de942,0xcf4872857806432be,0x285780d450cf001365,0x2980ef2889914ee3bf,0x894c07709694c07768,0xaeca223bb414c0770c,0x7946472bca222273b8,0xcb95fa027caf30f285,0xcc44a15e1b4143bf40,0x233d714447694ea22b,0x502ad11dc28a2]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 82 854 [0xfe14d94d74536d35a6,0xae35c9f1fba7c7ccde,0xe71d3dd1dc9e60aa6b,0xd2bbdf013c8ede6eee,0x7862cc514d377c3cfc,0x4506b8057e18da9c02,0x7037b991bdcfc1ae87,0x5373f4c1ae969b30d]) (by decide+kernel)
def stopd7_51:=stops 40 [0xda51924af28884acee,0x7e18a0759de2725111,0xaf9de61a1439da14e9,0xcd10ef605331de5330,0x4af8df1fcc14a87394,0x8a1dab8a19b9da00a7,0x2823e5f002890ed00b,0xcde1443a4f801450cf,0x5a578a3850cf145047,0xc650e600502acee281,0x9650af305028ce6302,0x4494e80a11e80a15ec,0x82a32873988e129cc2,0xcc2028739828346739,0x4e60a12698e6101431,0x8e52bc047195f70a1,0xd0010e50ee011ce578,0x24a662b0f]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 129 862 [0xf3ee77d104b5ce514d,0x9383aaea79a1b423e4,0x5763e71d3142213730,0xa6ccd9fb31b5da5698,0x37b9fb337b948de72f,0x676cb304d304df72eb,0xbdcfde637a37bd7313,0x2f306d310bafb84cec,0xa5fdcba213664ec826,0x912f73cc7946bca9de,0xd426c7d46bd6af5a76,0x1a135d]) (by decide+kernel)
def stopd7_52:=stops 40 [0x24ab0ed0048494ed,0xd12512b2f82ac494be,0xf0024aa8ed5000494e,0xc9e478064d2bd5547,0xfa5baab8fe1fbb8be0,0x907e99e1fb789f741,0xb0cf8e91fc3f5c17c0,0x360fd33d5647f001fa,0xfda467ea0fd27c0,0x3f4cf001fa10267,0x1fb18cf001faa8cf5,0xc01944afe8003f4cf0,0xe01d0529ce0029771d,0x3b8032995e00296f19,0x4a67806552bc0380a5,0xa0a533e3ac7f001361,0xf011de57808ed2bc06,0x438529dc023c4a]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 42 877 [0x4691b4e11ef2cfb86d,0x44d2d69c22312896a,0x47b8080100825a1123,0x25f18d728a44e2658a,0x4404106]) (by decide+kernel)
def stopd7_53:=stops 40 [0xbf1e640b720384ecde,0x5e8bd8cd9764070bd9,0x371fc39300bd65780,0x8838807f3a2100f721,0xb47519b2ec50c86637,0x552f57b4816ebd640b,0x4c7a95fc0554bd32d1,0xc625615f1ee312578c,0x8cbe703165f361892b,0xfb205b9818b2dc62c2,0xf961896976cb2f0bb5,0x3365f9968be97f1f23,0x8a48b26c44466cbbe0,0x9bdc0b14bf637205f,0xf8e49009937c804c84,0x3bc870447790099e06,0xa40bf21c221dec0870,0x205b71fc51]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 51 777 [0x6988a98eadcf2eccce,0x6ea00827786e81a592,0x6ee0fdd0ddc0dd81f8,0x10e9cc1bc0ac25fe08,0x124cfbbb370404f0c,0xcc37933ccff9808247,0x6c7]) (by decide+kernel)
def stopd7_54:=stops 40 [0xfe483205fba2058f7,0x2058ef204c25f902ce,0x2058e71d32058ef12d,0x92dc6e7717d1f63f98,0xfa3f47f1b9bc4fba1b,0x50dc93f1fe3fb81b92,0xbba202fa7bba65b2df,0x3d82e45f4b7742fa5,0xe3d864c85e379d0c99,0xb71bc402e771ece886,0xee91a3fba2178d7217,0x12ddd24696ee882469,0x97103d5d2e207bba90,0x409f2091e5f4818fee,0x4828fe42f05c9ae922,0x993e78640b7207825f,0x1019d2ec824]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 48 889 [0x6a7966e35af469b34d,0xe5772da64f953ca6d6,0xbfae3fd77faf52f6bc,0xa9e6d65fbcba7ac87f,0x1ad4f35]) (by decide+kernel)
def stopd7_55:=stops 40 [0xaf495705f122090f9,0x7204f86587c97c866b,0xe3f902c72f99747f49,0x79de902dc816497ccb,0x206bb6d440d76d20e5,0x7d2123f903852f8536,0xa206f24c9027c81c39,0x4de6f6a204de6fa4de,0xf998c7f661204fea20,0x4b881fb2163f902cb2,0x9f2026e4f986440e76,0x1a3f8615d2fc5744dc,0x5f9879027c811397d2,0xd207eae2088fd31120,0x2523fae2066e7eae2c,0x243f04a5217a41317c,0x413]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 58 892 [0xf0a7e72ea695d08927,0x13c39a664f29b536a3,0xe219459cffa25bc062,0xe9cf5b7293cb6e5009,0xe027864c9561dc5f34,0x9f7013c365c3f5f53e,0xb3]) (by decide+kernel)
def stopd7_56:=stops 40 [0xbf207325f189840e7,0x519ec6058c81ed21e4,0x11fc80588519ec6080,0xc52dd01027cf147f91,0x984040d730ab65b983,0x7478e5ac8a8ff2263f,0x72f9d09396ae049cbe,0x272dc49c28cbe0ab12,0xc843ce7304d653981,0xe01d0c99cee9274b73,0x39c00c9de33d276f13,0x719e002e771ce01d6e,0xf48b8fe33bb8bb017b,0x3717c28fb8af0c7dc5,0x1d8ff9b717d9b717f8,0xdc00b6e3b8008dc679,0x40771]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 87 857 [0xc29e03586b733075f7,0x2f7af3775ccc9e14fc,0x85e133a60bb775cf5,0x594c41c09a86f0661c,0xa687bebdcdaea9331a,0x971a3193c39cbd426e,0xf7bfb6284bc59655c2,0x1c115c01a1bfe975bb,0xdb80e0c0e0835dd6]) (by decide+kernel)
def stopd7_57:=stops 40 [0xcf400eaf19e21b789f,0x4b37446248f1744831,0x1a48f3744921e2e8ce,0xd123cc0067449230c2,0xa48cf00e841241c22d,0xdbc6bba5d78f50021,0xba19d2cc03abc63ba1,0xe8434920e01d2e2492,0xd8010f95e2087cb700,0x31cb67418e5bba49f2,0xbba14729dd118966e8,0x8418e116e8b37425e5,0xf25f1fc43497cbf00e,0x7cb700e8b1de004348,0x1929c03a21f39c4348,0xe9994e7752365bba9,0xe500e971cee82cca70,0x3ac05b8074b8]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 137 900 [0xfddbb95dcb2c7e72db,0x5897508cb8f94a5c7e,0xaec232e3fd2cb8f01,0x31f68a11963dd8fed9,0x3e5c635e3c05625142,0x7980345a6d7e2d7ed4,0x75983fbf14de98c11d,0xdae8a8f2f0475d78fd,0x8e7e8f35736bdf96b9,0x1b5fc00b15e3fd28b0,0xcdbf8fd4be600b0313,0xae623422acd1f5fc55,0xad30440160d6847bd7,0x2fa3cd6f]) (by decide+kernel)
def stopd7_58:=stops 40 [0x2f9eeeb316ee88ccb3,0x21a79ba25f2ddd0869,0x98ee8435574f308b74,0x4e700e8b1ce01d086,0x3caf00ea474e700e84,0x5ca43c4024891e012,0xb919d2cc05e0b931c9,0x3803c12bc2cc2e4a70,0xaf2160124c8f007865,0xbc5e80bc2fa67800c4,0x99a4cf017999ccf55f,0x5e02f5233e47c7f017,0x1af19e2af13f32f1,0x33c016bc6780bd10cf,0x2ec05e0e333c0080de,0xce95a00674ab19d921,0x806a24678666b2cc00,0x19284b30c766d2f]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 73 907 [0x6eca36fc9debbff0a6,0x251357277a9570fbfd,0x26d7f15b1e31289792,0xcbe963fd1f6a049886,0xb91547ca11275bf2c7,0xf95a6da118f08ca52d,0x307fad14ad24896]) (by decide+kernel)
def stopd7_59:=stops 40 [0x144bc1aa4831d9b4fc,0x920e18254b72498bc,0xa24679c2457800c2,0x2e451c24678a56127c,0x9244c43124c7c2e339,0x12487ccc2490e90c20,0x4920dd9b2289243645,0x44124878800c492252,0x8f3004921d2492723c,0x924618254b30c12a4,0x920618508248986982,0x123ac31c2475800c20,0x490b001851242c8843,0x92b00189164ac30a38,0x33c3120ad3ac006384,0x48ecbf9231fc004a92,0x4122c878009523c25,0x418699e00433799e0,0x3388fe0]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 173 918 [0xd9f297c91efe0894b6,0xb9f5ada22f67631ccb,0x28caf1b17ce52259cc,0x6f1b17f48225ca2f12,0xe4625138bc4bd389b7,0x293b5569b9adf93b08,0x7807410fce351571f,0x8945d97bc8945d9479,0xd125669bdaaf2847dc,0x2893c72200b02ca31e,0x8e7c03a123d12cf9b2,0xc8a24d1e88a59f28fd,0x47d78c4401623e6967,0xfeffa32e3c0562548b,0xcb621fdfdb19ad63f0,0x411f498fd6b1538d55,0x59fae02b1914898f16,0x316d1231729d7287e6,0x3da73f4a6dc7]) (by decide+kernel)
def stopd7_60:=stops 40 [0x5e007e491d600a34af,0x18a76809252bcaacb1,0x24a4a70124e578024,0x657006732bc033895e,0x95c91da024aca700ce,0xb30b129cc05994e00,0xb23d9d46f0079220c7,0xab18de796cea47803c,0xf956207b48f00cee47,0x3d91ecf23624785985,0x8fe2071c8f92d1bc03,0xe5871caf00c7257a51,0xc774a31c72bc025195,0x67d23c01388831e4b,0xf825c019d91ecfe378,0x7c988de676cfe4799d,0xd024]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 29 951 [0x69a912a121dd846fad,0x6fa54694e9689909ef,0x77807781fe64490da,0xefef773]) (by decide+kernel)
def stopd7_61:=stops 40 [0xd0a3f806832be4cc7f,0x9660355833c034391e,0x94cf001845840c3344,0x9dd962bda2c7f00212,0xc15c01a14af00d1657,0xcb707719fb82f8cf5,0x5e99f93e17a67a5780,0xf432ccf4ee43558578,0xab0ee0bd0cb33f3782,0xc9fc00406599c19686,0x9a347f3791fd255c07,0x33bc0087067b812f2f,0x9c1dc00b383bc03831,0xcae0be00e0404ee005,0x959dc17c00dc5c1dca,0x80383773b84383773d,0x9cee706265f49ab82b,0x6f2e0be00e12]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 51 957 [0x8475a7548d37bf4787,0xc93844dd79ae844d08,0x8d74d09bf522fd284b,0xe7c9d93b089a49e724,0x194e6d7d79a1118]) (by decide+kernel)
def stopd7_62:=stops 40 [0x701f300fe00e12a4ee,0xdc07c9fce03e462cfe,0x6267f380f919b3f8b0,0x97ce03e5a3cfe701f2,0x184383d97382f1c347,0x29c13c29c17d31c15c,0x174e1a34be0019c1dc,0x1899dc0043833822dc,0xf4418e01c49b9dc01c,0xaf0092e47c9c8fe006,0x8e57163b2e97c00b1c,0x8016495e01a448f005,0x94e00b24ae2c965f2f,0xb276578048523c01de,0x4af0bd5c5ec9e8fe17,0xbc2c354505e93f302f,0x610b10700b961da2,0xe2c2bc]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 51 964 [0xb7ff5e6d93e701a2af,0xdfa4117642bb27642b,0xc31289c5232967ed6d,0x4c7ff9e39174d38cc6,0x579463ce29116d9a19]) (by decide+kernel)
def stopd7_63:=stops 40 [0xcf1527e4f8014b0cf,0x8034a95ed263f8a38b,0x4caf0128253806952b,0x806972b8034b95e01a,0x195e0120caf2c8b257,0x69929c0062ac3b404a,0xf333c036101e68398,0x407998f28a3f8009b,0xdb21c95e00b0799de0,0x709b4ab2bdb084ab39,0x1c26d2b49f6c212b4d,0x4d96799e01b082cf4,0x304d98e01b6a31c0,0x6b8014d8c71471b1ce,0x6b8a6c23e6b8a6c95e,0x698a6c9626b8a6c16e,0x52bc51c6c638458a6c,0x79a7980104e6638038,0x8b6c]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 83 970 [0x2e765757873ccb9bb2,0xeb3670987f9ebe29b6,0x44d2c8c1a46a801a2b,0x89b518fb8fe63d708,0x57fc8e5044639c2231,0x76e88c52eaedd7a3f1,0x70f38c7ae73ae5dda,0x5eafb472f1ce4cf0d1,0x7ea]) (by decide+kernel)
def stopd7_64:=stops 40 [0x1b34d98e1163fed8e3,0x1020283806c20b20e0,0x4b531d2cc00831c036,0x90e478069d2bc008,0x4dca395e0026c804cf,0x3e5247f00136d3e678,0x8009b10133c004d963,0x95e00b1309de87a3f,0x6c18a76a59962bc013,0x5e015b4af00ad65780,0x70e578094b2bc021e9,0x23f8049923e5347f00,0x24dea33e53f515ed4,0x95126f2fc06a26f33c,0x9f2a7a8af4b7d5d8db,0x9e03535199e012df51,0x8cf01a83dccf01a981,0x66780d42026780d45,0xd41]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 55 993 [0x5d26ce4aa735f0edf5,0xda26cfaa48fe62e9ce,0xb8c5627f312c6599d5,0xf980640a2638a47b26,0x7d68bf4bef07eff79f,0x1eb7c5e7]) (by decide+kernel)
def stopd7_65:=stops 40 [0x62bda947f01a855ccf,0x2554af00d4a579df9,0xb80062d23b4035095e,0xf10cb83fcf19570c72,0xd30d303fce30c1fe90,0x2d65643fcab0c283fc,0x77835662ef072b53a4,0x8a99e0c71493c1aa29,0x9c51cf0638a0b7f06b,0x98cbe00596579822f2,0xd5257802cb2b8b2d,0x827e407897e01aac8f,0x72fcc4829cc482bc54,0x772bc5dc57caf54317,0xa60534a71778857b01,0xa0190789de00535519,0x919ec847cbf00c971d,41]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 64 1001 [0x7b284652f7dd7294c6,0x9f6b2694ff7be08dbf,0x97a1cc25f97d0e5bf,0xbbc50190ef3928bd2f,0x88a45e6c0640e3a4de,0x79809e0a6edf7e87d0,0xbf4de]) (by decide+kernel)
def stopd7_66:=stops 40 [0x9e283b49f14c847cdf,0xce7302c6c8e7147191,0x8af30c88d4e530c828,0x30c852ce740c88f40c,0x4e60b34a730c92e4e7,0x1918e6103239cc17b9,0xb8c8a730c8934c7308,0xd27d909cc43b656c7f,0x25a5d80d05a267e86a,0xe813727f011397c576,0xef0042a23bc068c067,0x17e2c380af2bb6af2,0xcae4bf47b2b92ee577,0x1fe02fc0602b93bc4d,0x3025d9de26e9765fa,0x7f0c26e5fcaf89b97e,0xaf5d80bd9611fd5bc,0x998]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 117 1010 [0x1f9ef7396295b3d73,0xaf7d38fb314228a116,0x714262c9b300fc16c7,0x2f31425f6c2dfe917b,0x4c65fa1f1791b997a5,0x9125891b316cdaf5b9,0x1f857fecc286d0af72,0x63404f1be7e28439a1,0x4f2d8467e02781ccc4,0xd6ed51a8b36ff04480,0xcc5b404f056fcc52cc,1]) (by decide+kernel)
def stopd7_67:=stops 40 [0xd80ef15809f1580bf,0x7b804acbe0abc05f00,0x151daa00603b44e701,0xe60969560089caf018,0x3c8f9631fc00612d3a,0x2ba67860b5897e00c,0x1a1acccfd07625780d,0xd8ffa1717ba03c4bf0,0xd0678ad04fccd0579b,0x1a1519aa0068334006,0xa003c511de00c44af0,0x119e8847cbf00b911d,0x108f9be28dec9f0029,0x2be5947f1471119e29,0xe59c7e5ad6857844a2,0xa47f683c65f9e7c02b,37]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 97 1027 [0xa4726cedfa4128e6f3,0x2880347b576faa5537,0x1d0ffe508fc537b3f,0xda19fafe7edfe2c28c,0xdb32f4aaa013c2f730,0x7fa7152e83ee61173c,0x42259d7b110846328b,0x6cc04f0a36fb2f38c4,0x473c8a56cc239b45e3,0x6ffd3c86398af137ec,6]) (by decide+kernel)
def stopd7_68:=stops 40 [0xb27e609d95eb84ecbd,0x4b58f6542466598a13,0x26d70c697234f2da5f,0xd54c7f0c3e65f8a18d,0x93eb83acbd0f10eb2f,0x816e5785ba42f45075,0xf8a0b727c2dc594af9,0xc2752bd713a97a42e3,0x2e3b55cc7f144ea4fc,0xd171bad170b29db31a,0xc534486ecc6890ed14,0x4cf3131a1ce2a63433,0x1a19e5a6d09f14d059,0xe5bc6f14d0ab4cf147,0x686b984bd2dd03427,0x98714bf1a91fd2ecc2,0x330e297d]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 64 1039 [0xaed53e9bc06b09d9ad,0x423f2ca8ac03580358,0x3f6d974fb76f301acb,0xb2f3ff6d972f6ddbad,0xe79f8a3e86df6dfbed,0xba7e7e875b73f5124b,0x1df6f5f50a4]) (by decide+kernel)
def stopd7_69:=stops 40 [0x5e7a39aa1de72f98b7,0xd6a5dcb8e62dcf46a1,0x22be5f8d48c397e352,0xf9e8e62bcf47317e35,0x32fced4f4cbb973cc5,0xd47f619861cef15f3d,0x317ad6e3fe66b72fe5,0x317c2b313f33315ebb,0xcc1465fabae62fc2af,0xfe93663316f9828cbe,0xc51ca8679822d29c50,0x77878aa2fc0080f131,0x77a8001e27780901e2,0x5e000f1f477800f154,0x85c90f52055c5eae4c,0x1842e41c02e48768,0x442b8af38b8af]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 80 1042 [0x412b52175ef4f175ef,0x7908f787085bd03a6f,0x11b76c63ffc5f6b9bb,0x6f844514242bb2d282,0x47bac4bd0a659cc75f,0x5be592491ee4913728,0x11890c6de73e95bb24,0x1dfc59188a51e1]) (by decide+kernel)
def stopd7_70:=stops 40 [0x78a5c16e6e8014b8cf,0x4b40060ed3bc51c5c6,0xbc0065ca92d001a42e,0x1ea95ed723fae0ad2,0xd6bd1fcdd47f6bb1fc,0xa3b54005c768090b8e,0xc9d4fd00bbd1da0172,0xb29db31705b9dab82d,0xe41432e0bf3c5705b8,0x42b8ad38b8ad001842,0x68a38b8cd0029719a4,0x32e29f4b40065c1da9,0x1c5c76800cba325200,0xae0ad2b402e0ad3b40,0xe9dab8844bd5d2ee5e,0x717ab847671da01708,0x2cd3b402e3d53b5ae5,0x3755c5eae6bb2f402e]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 139 1064 [0x4b3ee7ef6d8a5e967e,0x83a45e22f7ce23dfd1,0xe62ebb6d68a47bbc4,0xb686d16dd628406433,0xd463c537efb6cba54d,0xbde978bbfb3ecfa47f,0x7b88bee7f3ee47d9f4,0xa47bdc7621feef5897,0xcb77df3c6d38bc6a22,0xbcffb9a23e08fb3108,0xe8475fabebd46ed24f,0xcbf0b68b6dbae537df,0x14dba2b009e5a02782,0xb98a]) (by decide+kernel)
def stopd7_71:=stops 40 [0x7ab885cbd00b8cdced,0x5c76ae6bd2f5735f9,0x402e2c76ae0812f403,0x402e0ed3b402e0813b,0x402e29f3b55dc02e3b,0x40041ae3b402e9793b,0x7c1930549ec017463b,0x93f83261293f9308e9,0x1315c184263d83260c,0xdd93c29313c29317d3,0xe610295e003263b930,0x435e60848738a20527,0x4857800c21220e2842,0x505ba437400a48679c,0x2fd309497e28e2433c,0x6e21316e1923fa60c9,0x1309497c01315e9b91]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 158 1085 [0xf17db6dd69973146ed,0xdb4dafc46edb43fade,0x7d6846d74bd97eae6e,0xbb62907f5a51e6eadb,0x73e946ddb28d254516,0x8be54a4aea238bbca4,0xa5531ce55a4b0a293e,0x1f4826dd8b2b9259d4,0xcb15f1b64512d69a33,0xdbb7a4112896b4d198,0x12292c4b7a148d9114,0x48ac5aa4b7a98cb344,0x4b5a78916b5e788a71,0x258845aa4b4a8f6884,0xa5cb5a78f8e392d2b3,0x3688bcf8b5acc923e8,0x111894729e47051bcf,0x224]) (by decide+kernel)
def stopd7_72:=stops 40 [0xb916c21316c98324be,0x1340021218e01315c9,0xe2611d487e064c1529,0x326129489e2608f487,0x992268193064a44f0,0x293243f26264876061,0xc4c906ecdc149921b8,0x66102a43b40064c912,0x43240bf3c45102a437,0x105142121ab3042439,0xa42b4e242b4006109,0xa28e2433400a486691,0x21e8902b4ad007121d,0x21d862a9391e820c55,0x21fa984a521fa00c55,0x3243d4325217a98325,0x4c90ed4c9391ea21,0x260c9487e26129487e,0x426487a]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 136 1122 [0xa3fc2271088c72112,0xc59b719265d1775ae6,0xb3fd5bb65239f4a36e,0x7a2cbc5dd049ab59c8,0xaaa4daace5a25e924d,0xe9449bb56ec5998ec4,0xe24d36cdda228b4663,0xddab76f48225168cc7,0x45ba937e89622e4aa4,0x12f4e29158cc4824a2,0x8f8626f5444bd9bd51,0xd51121895e49bb4f10,0x7aa2202f071f2a491b,0x125092f7c6ed2c4ff3,0x4845211411238f922b,0xfe41118947284d120f,0x19f]) (by decide+kernel)
def stopd7_73:=stops 40 [0x35402648762649c8f4,0xc90ed0021218a23b24,0xa6067800c32a63802,0x1a605f9c628e3033c0,0x1c525f92e18505f9a6,0x20e18e0831c0064bf3,0xc0061010283800c20b,0x4000c2107001844841,0x611e907001842a41d,0x1842060030808341c0,0x640c0061119070ef00,0x31c006382107001844,0xe003080ad41db04008,0xe00405698e18405698,0x3bc31c0ed3bc405690,0x2b4af0c7231d618e7e,0xe2a605b99e28e11e70,0x98a8af98102578698f,0x1310bcaf9918ab]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 133 1164 [0x22623928ff089c5a39,0xbd237eba3287f0b2f8,0xe68aa01442f17c5c24,0x244cd44e8a75eb3ec,0xe12ced10d4ed552959,0xc7d21e9dbaa52b3dd3,0x174efd53159c944d92,0x5bc545ef8b3f52d1d1,0x9f29af957cbdb123a9,0x8fb9150922168f8a30,0x53e9202884613e3296,0x4a13e524251f346526,0x3dfdcf80a254344452,0x927bd4480c8667934d,0x7539ff69022423a916,0x7db61118fb9f8ea7c4,0x37e62cb6ebb]) (by decide+kernel)
def stopd7_74:=stops 40 [0xc29e64bd95f310bcae,0x57ccfc57cc0d32bcc1,0x73f15e30670af381a6,0x70e14e72315672315e,0xa679108a23c884e15f,0xb95e01b0cad1416e2c,0x5a647803d72b401e,0x879699c23cb4e5f49f,0x5800c29521e0030a90,0xcf0028e19e0030a8c8,0xa9be282b48f00282b4,0xe1851c0ed43c505b93,0x1851c8c85861473f21,0xe578b48de28e05699e,0xb733c2dcab4af3816,0x1fb1bc505bce33c00a,0x533ce13295e2898cbe,0xa26]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 124 1200 [0xbbac826b422e61cc5,0xd0881125a31d76fbd2,0x5a1cfe40892d0da5ae,0x359ef7a310bbaca213,0x32b30f7f7dde5db360,0xb378ff49119451f852,0xf014440ebd111631f4,0xc812948b6d246d17b9,0x91b575247d0787cf80,0x240d0a04484a522db4,0x1416b225e9214a52d1,0x7e6ffbe77ba94f8625,0x631f726f34d58a6f35,0x8f08e]) (by decide+kernel)
def stopd7_75:=stops 40 [0x8ef1831470ef15f8bf,0xe1c39c51c8c758a39f,0x26c52a27c504093e2a,0x504099e0051633c546,0xa80028cf002a419e00,0x99e0057a33c00a5467,0x19e1de005196005041,0x1463801518cb002a3,0xf169144f8a43b27fa0,0x7c505b90b9be2d2288,0xdb14ad216e6d8a2172,0x515085b9ae282dc634,0x14d7e4f8a0b797f35c,0x8e05b99e116282dcdb,0xc08a23c505b95699e2,0x93e3f6288f1fb144fc,0x44ca6d8a2632785131,0x470cb1470994cf08b1,0x8b1]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 140 1207 [0x82f3f1bf73f4808933,0x97c679f6ffa25f0044,0x31173aa6bc25f9eaf8,0x37c4c10d8980671176,0x8988098609844b36bf,0x9898c0984551426299,0x6753d784c70dfa2629,0xd67e1324132018802c,0x44405104c304ca3c56,0x798e6acfc265918988,0x99c099a6672d09982,0xab5e6268826819899e,0x1340cce3ad53ce4aa9,0xd9eb2f6f589a26b9db,0x2a2b338ab54ff406b2,0xa47b99bf5e8b99c35e,0x7a26a026986f3b6289,0x45426a1e89aa4789a6,0x5c1358ccdea13546f9,0x136400fc1360135413,0x144]) (by decide+kernel)
def stopd7_76:=stops 40 [0xbe2834c9f147034cdf,0x3918db15f89f1473f1,0x381a6678a3843a678a,0x18a38678a381da678a,0x51c57b33c51cfc678c,0x50f29c32c51c08333c,0xc71472319628e4633c,0x64f8a38882638ab870,0xfb628fe00544bf1530,0xf3191fc3347f0c1125,0xc0062c22295800dc0e,0x308d9649c0061113a,0xc00a895e00b0a89de0,0x8eb0c5bd1dea03163b,0xad2bfa062c73862d1,0xd8a57800c62e7596,0xef501a41da70204af,0xc1b67786392]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 266 534 [0x840e0c5ac4da0b3973,0x285cc4db0622b0159f,0xa6f3944ae332134860,0x80f6836bf09ba09b87,0xf421a331380137c137,0x9c407b604366b1384,0xce09cc09ca09c809c6,0x933e257027406f3309,0x44ea03dc3d0f6ff84e,0x4de3d087013b013ac1,0xdc09d4666c4ed04e20,0xd025701fe96289ac09,0x789e13c0cfe6277810,0x7da07ba04b2043a7a2,0xae09e809e609e40b98,0xa27b827b027a8c7d09,0xfe13e8144f904f80df,0x95e0b289c60818661,0x4f204ee330f7800fcf,0x13f09403f04af04fb0,0xf021e3313f8944fd05,0x3ee03df04e504e404d,0x4ff04f404f304eb0,0x4e033f421f0051050,0x27a827602984e704e6,0x4ff04fb05013c27b0,0x9ee67e1408f57c4d8,0x62d1068f7e80a20a00,0x41a02c7022004bf02c,0xc77f18505050405030,0x7c4c004930585900a0,0x87c6624a000b1dcd0e,0x5921839f13040892a0,0xdc4970d1f3125897b8,0x4980508050703b80d,0x6497b85940a0e04222,0x60a100450925130812,0x1ec4c325cc49a3b859,0x24d8661e84c402166,0xd106c0b340888f624e,0xd0898a0a14093a05bf,0x238a1677cfe624f1df,0x98c0034093e2bf42ce,0]) (by decide+kernel)
def stopd7_77:=stops 40 [0x4af5070af00187bceb,0x669de0030449de0160,0x8e2a3bc006695e0030,0xd60030609de71515e1,0x73b8010695e0030fb9,0xe3bc00618f3a800608,0x407e2bc006995e0037,0x64af00af256809852b,0x130e5698c85695e00c,0x1fc036395a01b1caf0,0xb0559dc01b24af989,0x1cc95f31a37cc58de0,0xb19f31e3f806cb23c0,0x32c3bc00ca99600654,0x9a57809912bc00cac6,0xcb36795e01b34ae00d,0x63de1d459e463a]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 76 1184 [0xab484a1428f5a1b4a5,0x4b524a4ba244c709d0,0x434143021a9d1a9fa8,0x6c14bef2921fe94921,0x2576fae953790f5689,0x4d099204a513200068,0xd32913942848e957a4,0x12dc2ee4265025a059,0xe6cfddc8c4620dbaed,0x2531fcf]) (by decide+kernel)
def stopd7_78:=stops 40 [0x5ba6085896e61304b7,0x8ce7006058ce730da2,0x8fe002c428ce700602,0xe01b54af00da657cc9,0xe3033c0206067cca8f,0x81820e00c08998e80,0xa595e6101c6083803,0x7f401ce5f802a32bc0,0xf804047a00df2fc39c,0x5e93e8039c9f4078a4,0xf404464da00df27d02,0x61515e60204af40708,0x673a014b25d00a596e,0x664a73132e5b803029,0x184b939cc4cd96e62,0xb9899d2d80182a339c,0x60424b6302125]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 198 1294 [0x9e130709829e1c3df5,0xebfe165affa514d2da,0xabe1c59405f2bf9ca1,0xb3d7581345bef59bbf,0xd2ef99ae8ad75a7998,0x485b6d431cfd5fba2b,0x1f5f21690d0c7357e9,0x6574d66d7d7b765ae6,0x993b48a9b1abaeb26f,0x523a576c06b0b9796b,0xaefac812e5bccaeeaf,0xede144ef52496b36d6,0xb3afcb11cb7359fabf,0x114996259f58e7d4aa,0xfc5f5fd4b914fb7ad1,0xc97d1172f200fcd493,0x7d52245e16e6efe294,0xe2ebee609be97d730f,0xb4dac200b06b4c12fe,0xc8a4e1518256cc5e41]) (by decide+kernel)
def stopd7_79:=stops 40 [0x73dd00d192e6267ca7,0x1be7b980e72dcc200e,0xb3080f3301be5b9840,0x84070e7308088cf308,0xcc203c535c01840639,0xcc204bd35cc200e735,0xc22cc2034cc200df35,0x4e6101c31cc2022334,0xc01838cc2a29cc0409,0x8985898e00c4638c3b,0x1de0044ccb9a11fc00,0xbd804495e0044e3196,0xb6c8f00db257806d72,0x9a31fc3bc015899601,0xf6dd3d92dcd04f64b7,0x9eb097a619ee11310a,0xba08b7479a79981ff2,0x8b1ff58b3ac22e694,0x22c7fe69ceb]
set_option maxHeartbeats 0 in
theorem stopl7_79:stopL7 stopd7_79:=stopg7 (stoph 205 1322 [0x9780be007e0a5810a1,0xa5e0a5c38542969a,0x6830a623b4fd73f0a6,0xcd045330ddf314c802,0x8a686698d013438357,0x67aa6145c36fa29a8e,0x73377a8a6c57c38a68,0x310c29c99e7c538053,0xdcafcbefe8a7478bc5,0x8579e2299199af8a14,0xc0a78275429a829d8e,0x314f814f4af8a700a6,0x2f33814d4d3b14fcd7,0x821809a351500bdab3,0x4b46fe9a37ad0a840a,0x1ae62a1804d0ed2fa1,0xaf52ea576fd2e5e2a2,0x405f0546331514d6f6,0xdf52c6f4a1520151cf,0xa50aed8a9225b42970,0xd2ca14bc1524b79ea2,0x1530cedeaec54b2be1,0x54d1c0accdede759f,0x3c4ba85f244543054e,0x154414c01528154015,0x57c35f1530152c1548,0xd38de555f154c14ec3,0xf019453d0c29e051b7,0xa19ab4c68aa6444c29,0x855433f66b478ff509,0x740aaa1]) (by decide+kernel)
def stopd7_80:=stops 40 [0x6f85f976116607fce3,0xcd485f972dbe17e5cb,0x7cd685f95735617e55,0xf0023819e00416e08,0x801022267801058445,0x8d882c838013f2c67,0xa041633c008d8831c0,0xf1010658cf105bd19e,0x8fd00082c83882d18c,0x9e00418b99e0043709,0xc0083db33440418409,0xc0080c53340080c533,0x810141c03718831,0x5022419a01b94418fd,0x2036ccf1010720cf,0x20224cf00207bccf,0xdce20c70020c24cf,0x20304cf10106a8cf,0x98a20c700207dccf,0x20c04cf00205bccf]
set_option maxHeartbeats 0 in
theorem stopl7_80:stopL7 stopd7_80:=stopg7 (stoph 156 1364 [0xcc5570d96be2ab046,0x85f8dd701d41564156,0xab4183509548353953,0xc605481528ab600ea0,0xf538d1a1c558332feb,0x697d42ae11e11a6fc7,0x538567c38ab2660200,0x313a94d8aba476fc7d,0xc04005e60201e94040,0xa855e055d055c315ac,0xa5dd3a10a8f6a6fac4,0x41f51e54dd59bfd52c,0x157c7eeb58ab4665d5,0x5c6bd5e224b8af37e5,0x5610561006c331580,0x8eea6dac5685620040,0x563165a1732dea0ea,0x6d4755365785650564,0xb4af0acc4a5ad41950,0x7505d473534d785670,0x5a0f1bd2812a0ad016,0x4cd5e15a48691710a1,0xabd295f504d41551c5,0x6be78757b5cb5fc62b,1]) (by decide+kernel)
def stopd7_81:=stops 40 [0xb82020d07008020ccf,0x818f33805c106380,0x808733800808733c,0x830333c01be8831c,0x817341c03748831c,0x4263a0e0040b998fd0,0xbacc70020dfcc7e800,0xbb47ee8026bcc70021,0x80c52f5bbc7f2471fd,0xf12fc305517a6863ea,0x7dc2cc22510cbf0896,0x80043cd89dc9923d87,0x10e73e5f000879b33b,0x2c6963bc00e484c99e,0x4cf033c008df03bc0,0x15ea3815fd0b703bc0,0xbf8462bc20f815fc3d,0x136a57f00e32bfa702,0]
set_option maxHeartbeats 0 in
theorem stopl7_81:stopL7 stopd7_81:=stopg7 (stoph 84 583 [0x78abe02f92d7c05f25,0xbf4a25495ff4b98ad4,0x157cf09500ad606980,0x24a00403599bfe0144,0x15b001009431d02f10,0x286e61a6b6d0da1b5d,0x8aae1bceda02900321,0x2902ac02ac816ffa3,0xd74a9be1b40640ceda,0x815b815b4b424d3b86,0xba542b791fae6dd156,0x1a81dee]) (by decide+kernel)
def stopd7_82:=stops 40 [0x5023658ef00b1e58ef,0x5ca0b04c99e026dcaf,0x48e57802472bc03769,0xbc7bcb15ea091caf2c,0xe58af00dde57966f32,0x797f962bd314b15e3e,0x137257dc2c53dc2c5,0x872d18ee18f2d18ee,0xf2bcdf4b15edea58af,0x7ba58cf6f72c579637,0xb5be4b15e60a58afe8,0x204a7b810257a839d2,0x2cdd9daa000629db70,0x8a76800c59bd3b4006,0xda003166fced00b221,0x5fd000629da0031631,0x56800871013b804e09,0x1becaf50996]
set_option maxHeartbeats 0 in
theorem stopl7_82:stopL7 stopd7_82:=stopg7 (stoph 113 1371 [0xe9ddbe2b8018e46d7e,0xcae86d8e03202da42a,0xaf0e80820ae0672dae,0xd6ca2b8868f6ad0da2,0x3519bf2cd146ba1b4,0x7403b86d62b6810db,0x479532d5a6eb15b80c,0xb76594572007725eb3,0xd305be2b78df157c31,0x45730d5f0cc4982686,0xeced0aea0ae83b341b,0xa2bb9dcc2bb061580a,0x6c05611bf5c5780d73,0xbd342bc0f7d77c7c0]) (by decide+kernel)
def stopd7_83:=stops 40 [0x31bc02c995e01becae,0xa2406d9da00d0cad34,0xb641a195aa2437e9da,0x920af2ff9056a83432,0x999e60b20adb920a7b,0x33c02ca86d9dea001b,0x4ed5011257800db373,0xcd94e0270caf500030,0x88677800896f13bc02,0x84495e113e8af00112,0xfd0224af0898c57841,0x8ed0138a5784487195,0xb8a8a7b8a8af00182a,0x1a0304cf01a1bfccf,0x60acb9de00305ac4ef,0xb8e0273809c72bc00,0x99a2de7380b82de738,0x4e495e0044c5bccf00,0]
set_option maxHeartbeats 0 in
theorem stopl7_83:stopL7 stopd7_83:=stopg7 (stoph 73 1378 [0xa108af407b8af206d2,0xc9dc22bd9eb7c2b9d7,0x4ce8af80aca7a6ee2b,0xae27a50e2741b615ab,0xfe0afc0ace5a2be968,0x4a6c8356812a0ad00a,0xaf8afe514fb8950afc,0x58205812df4580311a,0x29a2b48de2c18de1b4,0x4b6983284d]) (by decide+kernel)
def stopd7_84:=stops 35 [0xcc7017231c60272caf,0x780b88020d07017044,0x499ce0111caf005265,0x239ce02e4e69ce02e1,0x1018e1de02e1c602e2,0x648de0044d334c7017,0x9dc0273caf0099255a,0xb00224c63b400c7843,0x8739f3bc00c7a24c64,0x21ce7cee00e0657800,0x873b80043b819dc00,0xcaf0010eb3277009d1,0x9d72bc04ea95e0274,0x2764af3dd002e6678,0x804452bcf74026399e,0xf95e02774af013b657,0x9e12bc04e]
set_option maxHeartbeats 0 in
theorem stopl7_84:stopL7 stopd7_84:=stopg7 (stoph 84 1412 [0xfecebe119439065377,0xbe1af9bbfad349d66e,0x4369b5840160d69245,0x9f144b336674466fa4,0xa291afe5a3b122892a,0x9d348226dd089ae749,0x74892cf91b9851a4eb,0x12024047f75a02006f,0x2c7ee9]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++(stopd7_3++stopd7_4)))++((stopd7_5++stopd7_6)++(stopd7_7++(stopd7_8++stopd7_9))))++(((stopd7_10++stopd7_11)++(stopd7_12++(stopd7_13++stopd7_14)))++((stopd7_15++(stopd7_16++stopd7_17))++(stopd7_18++(stopd7_19++stopd7_20)))))++((((stopd7_21++stopd7_22)++(stopd7_23++(stopd7_24++stopd7_25)))++((stopd7_26++stopd7_27)++(stopd7_28++(stopd7_29++stopd7_30))))++(((stopd7_31++stopd7_32)++(stopd7_33++(stopd7_34++stopd7_35)))++((stopd7_36++(stopd7_37++stopd7_38))++(stopd7_39++(stopd7_40++stopd7_41))))))++(((((stopd7_42++stopd7_43)++(stopd7_44++(stopd7_45++stopd7_46)))++((stopd7_47++stopd7_48)++(stopd7_49++(stopd7_50++stopd7_51))))++(((stopd7_52++stopd7_53)++(stopd7_54++(stopd7_55++stopd7_56)))++((stopd7_57++(stopd7_58++stopd7_59))++(stopd7_60++(stopd7_61++stopd7_62)))))++((((stopd7_63++stopd7_64)++(stopd7_65++(stopd7_66++stopd7_67)))++((stopd7_68++(stopd7_69++stopd7_70))++(stopd7_71++(stopd7_72++stopd7_73))))++(((stopd7_74++stopd7_75)++(stopd7_76++(stopd7_77++stopd7_78)))++((stopd7_79++(stopd7_80++stopd7_81))++(stopd7_82++(stopd7_83++stopd7_84)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 (LA stopl7_3 stopl7_4))) (LA (LA stopl7_5 stopl7_6) (LA stopl7_7 (LA stopl7_8 stopl7_9)))) (LA (LA (LA stopl7_10 stopl7_11) (LA stopl7_12 (LA stopl7_13 stopl7_14))) (LA (LA stopl7_15 (LA stopl7_16 stopl7_17)) (LA stopl7_18 (LA stopl7_19 stopl7_20))))) (LA (LA (LA (LA stopl7_21 stopl7_22) (LA stopl7_23 (LA stopl7_24 stopl7_25))) (LA (LA stopl7_26 stopl7_27) (LA stopl7_28 (LA stopl7_29 stopl7_30)))) (LA (LA (LA stopl7_31 stopl7_32) (LA stopl7_33 (LA stopl7_34 stopl7_35))) (LA (LA stopl7_36 (LA stopl7_37 stopl7_38)) (LA stopl7_39 (LA stopl7_40 stopl7_41)))))) (LA (LA (LA (LA (LA stopl7_42 stopl7_43) (LA stopl7_44 (LA stopl7_45 stopl7_46))) (LA (LA stopl7_47 stopl7_48) (LA stopl7_49 (LA stopl7_50 stopl7_51)))) (LA (LA (LA stopl7_52 stopl7_53) (LA stopl7_54 (LA stopl7_55 stopl7_56))) (LA (LA stopl7_57 (LA stopl7_58 stopl7_59)) (LA stopl7_60 (LA stopl7_61 stopl7_62))))) (LA (LA (LA (LA stopl7_63 stopl7_64) (LA stopl7_65 (LA stopl7_66 stopl7_67))) (LA (LA stopl7_68 (LA stopl7_69 stopl7_70)) (LA stopl7_71 (LA stopl7_72 stopl7_73)))) (LA (LA (LA stopl7_74 stopl7_75) (LA stopl7_76 (LA stopl7_77 stopl7_78))) (LA (LA stopl7_79 (LA stopl7_80 stopl7_81)) (LA stopl7_82 (LA stopl7_83 stopl7_84)))))))
def stop_x_7:=toC16 stop_d_7
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_7:3395=stop_d_7.length:=by decide+kernel
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 167 167 3395 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nl:=3395) (nx:=stop_x_7) hs stop_cfg stop_l_7 stop_n_7 rfl h
def stopd8_0:=stops 40 [0x22fc764117e29208bf,0xc10e7c7fc07c5f8a18,0x9f1fc09f043f873e2f,0x27c779204f8fd200,0x8fe1d9045f16a822f8,0x13e3f010e7c7f6204f,0xbf24f8bd0009f1dc48,0xbf0528bf05b8be05b8,0x44b2dc4cc116e26608,0x7608854bf04b3e5f82,0x68bf1210a92ff10909,0x21213f8484717e243,0x21213fc1090843f86,0x90ce3bc0021213bc8,0xf90a8fe2663bee1fc1,0x9095e20484bf202425,0]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 205 167 [0x5d690b56eb4bea9cb6,0xc28c5c2a7624c62e2b,0xb76b6ed516cadc11b6,0x6da6117276ec49b893,0x91b6dda76b72994b69,0xf24ddea52ab6c8ff29,0x72310cb54cbeb5c7e1,0x3e7b8fd5ca9ab234be,0xf8f94e9fce5f561f4f,0x5ca25ddf2907be7971,0xfb38a47a3a9593ca65,0xd3de5312497bb7ae7b,0x9fe25926935cbe4125,0x3b553bb912297649f3,0x7e2712793712092c9b,0xc5e39fa35cc26d28c4,0x9233fcfb194ba4d18a,0x80a01788c9a602812d,0xa015bc4313880a065d,0x8eb28c691f00]) (by decide+kernel)
def stopd8_1:=stops 40 [0xc500bfc568bfc508bf,0x87d621c5fe20438ff,0x44811f38811a3fb102,0x87de20550ff04b0bdc,0xd811f7898023ef1027,0xbc584117e0a78cbfc5,0x408ef44f045f8b0822,0xff1122ef1029c7780c,0xff1342ff1222ff1322,0xef1302ef13c2ef1542,0x1fc5846f1611ff1762,0x8af0188af0188bf44f,0xc33c117a7be08bec53,0x8bf451045fcf2822f,0x5a1452fe50a2976492]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 269 209 [0xf549d32a174b7fc993,0xa7f2713a9baa87be53,0x2ef740480805b1c49b,0x4024059926e2566bae,0x8dc7a2eeab1256275c,0x96797bb7623656311a,0x92a7b67bfb7631b262,0x9acc41fd49368ba02d,0x3755cec4b24c9da023,0xb6b73305d77eec5c9,0xa4d95487cc1ef09363,0x89b0feb112849b7c49,0x5d5462452e775e4d65,0x86202d93176c482552,0xa2ee8eb5699fba4a98,0x6cf70ff65cb3aa7656,0xd49d94c20260460926,0x9862992b948a66011c,0x8c42ec9c5621e1c360,0x28849d710e1289c5ca,0xa5b262d9db12543872,0x2b5a5d3d7ec3eeec5c,0xef9b89335b99b1f853,0x148a271769c4495895,0x9fe66773dfdab]) (by decide+kernel)
def stopd8_2:=stops 40 [0xde08514d1fc38514bf,0xfe0851671de0010a29,0xa5f9248fe8a23f8678,0xa297f50514bf4428,0x8fe1459c57801452bc,0xc022fdc02947f0c052,0xce5f8cf822fdc022f9,0xe7ac117e0a7a4bf053,0x28bf383045f8231f2f,0xa6517e082a651fe5af,0x4a2fed4a2fe14a2fc2,0x1f63a517e0874a3fe0,0x10fe052821f61260a5,0x14a3fc14a087d0294,0xd860528fb240a51f24,0xb9f6c014a3ec14a787,0xa507]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 256 268 [0x88f7367776f3977cd3,0x4b6189bde60894562e,0x7b4dc85396134c54d,0xe1c2212ae838c4255d,0x58ba2a7b5a4caad8d0,0x4e597552f62ce65b49,0xcfb6cea4ae5548d2f6,0xb553d8ced5d6c59b3b,0xaaa7b4a1ee1eeef395,0xbbd6dd88a72ef59b70,0xb7315fd3fadadae50f,0xea360fbb2b649bb74d,0x6efe627641fbb5bd7e,0x96117be654933422aa,0x5b3b9126930971b6af,0x8880b61449b765587f,0x3d128934936e7493ef,0xe932db394f50fdbbe2,0x6779929f27168cb64f,0x96623f17558b6ed94f,0xcaeec9da3698a34a44,0xb195320924956eec49,0x3961493a659ca76e63,0x5b3b92a9769f756c02,2]) (by decide+kernel)
def stopd8_3:=stops 40 [0xf82941aa7df60528fb,0x71de0014a3bc402947,0x3831fdc0fce07f052a,0x9560bb2128bf9410bb,0x2517f28354bb0d28bb,0x92f8116c97e02515e2,0xb4a08bb0499e5e822d,0xe5b8231b2ec118d97e,0xe10fe1808b5cfeac5a,0xd08bf045aeb0fd045a,0xc38bfad00bfad68bfa,0xdeb02087f561808fea,0x1ed5811a3deb098823,0x4011fe1e608bfac08d,0x6042b67b86ac08f7ac,0xac1ae08f79ed045fd]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 258 319 [0x692b7a87d3b14a9bae,0x9715c6d6cba2ed324,0xe7dca5d489016c5696,0x5c1188ec45f8934954,0x442557a2e133f1553,0xb27766c04400442554,0xdd8b6b008812b948fa,0xb3eb1b78ad9ce7f36,0xde78e5c225188f8044,0x6b672f96a9d8dae74e,0x9fce5f4e990c65ca65,0xd9de72fe523aa65cbe,0xc6ceedac57fb63db48,0x97cc2dddad87f577d9,0x61f9265f305523571f,0xb2ce59ae3f769917c2,0x45967cb1aeef38fd59,0xb7ae7396600d04acde,0x307ddd6de7311c89ad,0xb917f52f9c95e6e3f1,0xbe31f2694f97baa79c,0xcc5e9571fe7776f35c,0xf77a9748c7c9a75cf5,0x9cebb1249d65d3ea61,0xdb532b6b5cbf6ddea5,0x7b9d]) (by decide+kernel)
def stopd8_4:=stops 40 [0x3deb08047bd60510f7,0x9f12fe7bc117f58172,0xfe0859cbf10b045f82,0x9c7780ac08ef015811,0xfd61312deb022feb02,0xeb04e96f58817e1e63,0x6105bd615b2deb342f,0x1c117e02b15e2163fd,0xbf199045e903822f88,0x2822fe7cc117eb5208,0xed0a797e15229e5b91,0x7f0c0429e7f0e14f2f,0x77900429e7f820829e,0x3f8214f9c77800429e,0x797e44a3f8cc8fe40e,0xc7045f8014f2bc80a]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 298 340 [0x16005fa51c7fada997,0x594d4be9eff3bbd4,0xaa6ed7f05e405e005a,0xcb82f6571fbb360bd1,0xe9ab84be6b45d7f754,0x83fceefbe62c23f35b,0xb800b700b480b300b0,0x2bbb57605c88fbb160,0xb1055c93ef5c5d417c,0xe82fd5f3caa8ffbfa0,0x6f016a01670c0b180b,0x59b05d805f89417101,0x7dce0be000d00bd9dd,0xf5d4bd72fa7ae7357f,0x9b5cfaebe732a0bf99,0xfdfe7cfea2974f38a9,0xb0604d53b7e0600ce1,0xfdb17ecfaefc1821df,0x2c1843d9cd5c183358,0x8cfed62f3e6d58bf0a,0x7b793d53060c161060,0x6b418601852c64ec99,0x6b9e7f3b4cd98b4cbe,0xddeec189058310030e,0xe1f38e74c18a15ef5e,0x3ce2f3af3fef98b9cb,0x31a031803167bbeaed,0xc741870c0c79a831c0,0x181862c0c29adb062,0x6248fe7063076d831,0x3fad06287577418d35,0x93cfde68f9fdb418e3,0xa71fb60c81ecfaa629,0xe064036bce0c89ed5d,0x1ec535a0c899c3]) (by decide+kernel)
def stopd8_5:=stops 40 [0x22bc12d597e18e08be,0x9087f0c041527f1098,0x9347b020a9347b820a,0x9587e92041527e820a,0x1ca5e86041527b820a,0xfdc14117e08e2cbf04,0x421c5fc2b457820852,0x1fc0a1043fc602847f,0x2347ffc0508fe05082,0x200a11fe0a11a3f814,0x3bc302847f8284b0fd,0x21de0a106a9fec0142,0x41ca5e800508ef050a,0x2fe11c597e5fb08bf8,0xe104297e13e3fb82c2,0x32117c12708bf0851f,0x108217d08217e]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 416 402 [0x645f2b2a4acbf6ce5f,0xf7a5d0f99b5dd3e5f7,0x9246ceeb9ef95fcbf9,0xade6d5fedb6914aea3,0x3bbe52d10164f64bfd,0x8bbc8fc52896722fef,0xaaec862eebcc4df76e,0xb4fda7ea51fa2e3198,0x66ab9ee98477eb178f,0x7ae5fd4938a9d95232,0x120af6569809600901,0xc807c2652cd4a00680,0xcb2df5f314cb215739,0x32602595e49f7a796f,0x574d2cf299b01200d7,0xa32de2a4d473104a7f,0x4d4e6ee9ab3ff495b4,0xd767feda69954fbfbc,0x31cd4412ac3fa934d8,0x5ed14d28cb6880b27b,0x8fe514bfbfac4d1cbf,0xc669957c4041004b2b,0x3eecd2f45ddfcd3007,0x7eafa5168927ee524c,0x4ad2090fdbb9bde5de,0x2c8b2d3cc4ad1d34e8,0xd78e1ee5fccddd5cd3,0x2eaee9b4f7b4bfad2e,0xa6a95b31012c095a4d,0xbbf995af0eff932660,0xfd64d52f0988d08aa9,0xf8216596faf012c0a7,0x993012c0cb3f849300,0x833ca34bc530120097,0x2f0bcedde980960404,0x6117e7201f12d30120,0x40258594c804825809,0xf4c98e6af340592bcc,0x5a2b7f76639196453d,0xd314725b28b2601642,0x3bfbbd12c956996154,0x920164dfcd2d536bcb,0x9480b22e4fbaf3893a,0x3390164148a4aa659]) (by decide+kernel)
def stopd8_6:=stops 40 [0x8488af2108bf8468bf,0x6108af84f0bf0d08bf,0xa215f08354bfed08bf,0xc097e02115f0b917f0,0xf041425f9c6822fc11,0x3ad1ff02d17e20608b,0x7f8c0568fe1d68bf04,0xad1fc0ad043f815a08,0x15a347f02b468fff80,0xfd200ad1fe5015a3bc,0x5a3fc15a587e920568,0x6b91fe0ad06a9fe181,0xf9f5b45f800568ef05,0xa11fce36d17e70368b,0xb45f8818fe20768bf0,0x1968be093]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 430 435 [0x1e501d001c80a38a5f,0xe6741d11c9f63404b0,0x3cc2b60e696d03ba6f,0xe37d783a403d003ce0,0x6d4ff4583c203bc03a,0x81ea01e903ee534b1,0xaa9fa0ec00e98ac1c9,0xd8009603d66614ca85,0xd92bcbe107b4dffd83,0xed06da0ea0dec1341,0xc07b808aacbccc0f10,0xf9ca6ebcd2f07c007b,0xe14d534b542283e26f,0xf180ed80ea9284be9,0x3602901ccc5f0fa2e6,0x70afb41d6004b23f2b,0x2a83ca0b0790077c07,0xa12c1f32bc1ec01f20,0xa74507d44e654be0f,0x4ba7b4404f0bfabc4e,0x5ddb2b683ee2b07d8d,0x4048022efa6d013cae,0x3fac47f3f015007e0b,0x2fc05427f607e40150,0xb550ba9f683f603f4,0x9000a877ef013c015,0x8003403f2393cdab70,0x3fa03f8055af300a,0xa7fadae83fc00a8009,0x41ff15741fc25a4639,0xdb4e269805915ef3ff,0xfd4fdd16d96a9aecfd,0x8fed15d07f49651f66,0xbf155f4200063ec72f,0xbb7fc201058fdc0fc1,0x7680c82799db41fa3b,0xab35f809e040004042,0xef797df013cef2f74b,0x53009e770ffb3f97be,0x1dd5f41ff0221019ee,0xdcbe66573ee02a0102,0xa0fd802a00fb9697fb,0x5a0ff002a09845de4b,0xf84d5f3f0987e98402,0x7b44269610286aaf11,0x2bed01504ff95d9509,0x210482c20802070206,0x500240116eafc0480,0x47eaac67e10150961,0xf0bcec0320bf3f80a8,0xcfc01a004f027f082c,0x1e0b0838083408305f,0x9010893f3f84201784,0x2c95e6084c01509610,0x637f48cfcd5fdf8e0,0x228d410a02f7c20c02,0x10b91e5842c042a00b,0x28d4]) (by decide+kernel)
def stopd8_7:=stops 40 [0xb468bfb410beb410bf,0x2568bf2168bf2968af,0x6568afb548bfb560bf,0xb4f0bf0d68bf6968bf,0xb917f68354bfed68bf,0xb2f8109d97e02d15f6,0x3ce08bf042f65f8213,0x403fa00e27c10b597e,0x28010fe050021fe301,0xfc0a01a3ffe02807f0,0x807f8280b0fd0500d1,0x802765f4013b2fc302,0x2fe00bd97e8ab00bf,0xfc5ac7f802d65f8f3c,0x40085f8c805f049c02]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 363 433 [0xef841a040e100b21a6,0xa6086c086808640860,0x4002c853faf0164ef9,0xfd80b204380a107010,0x2428e297c059021d2b,0x3071c3df0878083c08,0x10c1df087c4dff0840,0x7abb1ff35f80c827ba,0xefa5b414f33aa80a82,0x20103aefca1ee60864,0x7b98bf1ed1fa6697c2,0x43404283784227a15,0xb5b2c55534ff458438,0x504110802781f66753,0x422225085408485610,0x2a01119997c22d5f,0xe10b15e1129dff6112,0xc227153044c77e5375,0xa847e566c2ffe66f53,0x810d810b95f6842600,0x4d7e1140108781610e,0x7045226e2fcbaf0890,0x7d422b131422a13b93,0x82611fbb680a8171fe,0x3efbff373b6845800a,0x1701168e7422c02291,0xf08c4b423037e11781,0x8c808b4ba975d6ea3,0x611a852d2708d008cc,0xc04543a9dc11704652,0x3902381c11b8505046,0x37a804d03fa8456582,0x1add6efd3845e6bb89,0x6d25e3f9f7e11d811d,0x8239023c23f9dc1181,0x423d358ff397dfd9db,0xbb08f408e8016c2ee7,0x62047e5a4917411f09,0xe1201bf08e47046604,0x69b8229130904013ce,0x91071fc2431c1210ea,0x8af5bb4dd091809140,0xa13dda612481240123,0xdaac24d024c024b024,0xcaec13f84581fc2ea7,0x127812715f680a827f,0xc2520fe10944161280,0x68494009a3a02a12eb,0xc04d022d1c12700e29,0x5a184885a12a01299a,0x9a045c049e038c048e,0x1d700]) (by decide+kernel)
def stopd8_8:=stops 40 [0x2900bf8068bf8010be,0xa017f01617e11b00bf,0x1e17e1a017f01117ed,0x42fe007b97ec2017f0,0xe31f3fc10e1553fe04,0x22a52fc10e31d3fc10,0xf0438284ff255045f8,0x1fe15e0871fc08614b,0x10ff180871fc126087,0x10e3f810e087f021c,0xf821c68fe0438d1fff,0x71fa4010e37ca021c7,0xcb0ff08d0438ff2408,0x87223fc10e587e821,0x7f821cf0ff0c0871fe,0x43fc10e0f73fd8021c,0x871be0874]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 330 597 [0x75547624d2e7482432,0xbd31ef9d32404d1624,0xd0a7ba7fce95291236,0x771fa6a1d2914e3fe5,0x9faa21f4422d5daf15,0x4d5efda2a12f1242b2,0xde62e93b391fcbbcb2,0xba7e724f749d6e610f,0x7bd40a27167687ce87,0xcfbcdba40240e016c7,0xeac5d3b9cad92736e2,0x4b3bf7809e39e0af73,0x8ee53b4202415ddb40,0x37290ca571edd5c026,0x9a165d25dad32cb2a,0x44a01344c95ea4f9c8,0xecab94aed127cba0a5,0x3299ba67a9dd404d32,0x4d3ca4c0a3aa91aa5,0x217afdb6ba771663a4,0xe98947e8bc7f395a4e,0xe8bd7b3b74c4a3f9f2,0x3b30120ef1cb3afd21,0xabd3774edd3affee99,0xaefde03589e7b524b4,0xbbd74e0aacb449a5db,0x3977016c18f44ea4db,0xb63a0240402d89939,0xb016c755a64b9d38d8,0x5aae975fecac932711,0xb63c7224925128d3ad,0xe4efbf7809e1477100,0x25c9537d249852c55d,0x5d4a5d2764048335cd,0x977af9766dd5265dcd,0x701204e6bbe6997ee9,0x4dd00901c549a6f4ef,0x184da]) (by decide+kernel)
def stopd8_9:=stops 40 [0xcbf1c2aa5f800438cf,0xe31d2fca64717e38c7,0x97e4aa38bf2a51c5f8,0x851c5f8e0a12fc70b3,0x1c5f0498e2fc6147f1,0x345f8e085f0e085f8c,0x1c5f901c4f941c5f8e,0xbf1d60bf08d1c5f92,0x8bf1d48bf6c38bf1cb,0x8bf68389f1c88bf643,0xcbf6038bf1cf0bf0c3,0x1e00713e3a217e383d,0xe1e91f810f497c0071,0x823b8119197c088acb,0x1042f80057]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 492 608 [0xffe7ae1319deedfe4e,0x597a736f4dad5a0240,0xfdaaf9d32a552981a7,0x740a700a6c0a6834a8,0x4e204dc36b41338e0a,0xc050404fc04f804f20,0x528053e053c051a050,0x1c15089edcd7785400,0x40a904fa93c2a302a2,0x2a73bc2a602a4330a9,0x549980903805b02a80,0x155198556055430541,0xcce157015681560eae,0x15889f5dde70ac00ab,0xf1ff59d7ce15981590,0x56e056c056a056867,0xd59b73b75985720570,0xbc2a60054001a33a53,0xa805760574040482,0x38048039f78096053a,0xc0048137c68df78034,0x12c0af8cfbc2bd02b,0xe57da02409ff2bb261,0xe02c20585820580057,0xe865d7858604048003,0x2b402b11c16200268,0x19a42bf02bc2d242ba,0xc802c7004d02c602c5,0x9a7cc2cb02ca02c902,0x73248580594809a66,0xb400b3c0b380b340b3,0x340b4c705a4270b440,0x4b090aec0ad40ac801,0xb540b506290b040af,0x5b19e70b600b5c0b58,0xa02d918242c22ba7c1,0x14f0ecac7cc2db02d,0xcc1c16e09e6d356024,0x379dfe9b82dd004802,0xe02cd02dc2ff4f0abc,0x6b02e102e002df02d,0x86be9b3a7574dddfac,0x6e4f985c6670b880b7,0x1c1728024017206d31,0xa71b016c0b9c4c2e6,0xf8980b605d02b52a95,0xa80b808fd7ce174816,0x816a016289e70bac0b,0x82ed130a7a61760170,0x85dc385ab01208f9b,0xc61cdd39f7baff0bbc,0x9da16c82c2d502ce02,0xc15b81d75617881780,0xb0cac90bccef0bc8cf,0xf502f415d70b1c5e90,0xe009005ec672c2f102,0x85f4382f902f83385e,0xbf07043e617d81640e,0xf99c2fe13e5ab0bf40,0x592043d43986006617,0xcc2a71d7f860205ac0,0xa15f014e898090278b,0x2da02d702cf02ca25d,0x8189b82dd030202dc0,0x802401768182818201,0x70c000bfc9617c0177,0x802a51d7f854206026,0xc015999c2b002ab02a,0x6801206e183014e815,0x5a00596058836f4e0a,0x308030702db3385b00,0xb02e902e702e602e30,0x30b030a030902ec02e,0xb02f9030e030d030c0,0x31203110310030f02f,0xc54b4bdb3c31403130,0x5099856aafe5d5d930,0x62e2a5ecaaa18b02c,0xc58776c5b06320630,0x646b2adab6099c0c64,0x16013401]) (by decide+kernel)
def stopd8_10:=stops 40 [0x22fcb6c117e09344bf,0x29c778009304779a28,0xc2408fe053ee5f0498,0xf83012c3f8612047e0,0x411fc08374bc180961,0x548fe6c3011fc3027,0xc319023f8602f07f0c,0x87f0c6808fe180911f,0x23e86068823f8602a,0xc04f0fa1809e1fc186,0x7c33b023f8630047f0,0x43f835c6023f8108b9,0x5c8fe103011fc3014,0xc006023b800c047f0c,0x117e26a08bd180a71d,0x1d5045f861822fc504,0xf020868fe1310410fe,0xa02087]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 250 794 [0x2ba5d0134ce402c862,0xdb2ecad6f3c04d004d,0x92776524f92daad953,0x73478d2a5ec45cd3b2,0x2495eb674b514ace91,0x6b35dd127cacecd6f1,0x55285b4d1517ab4daf,0x1008e3a2b8b9654dae,0x3aab4bad3274e4d5bb,0x30a8daa3ea918a4baa,0x15402383114a2f1cc9,0xd3bad80470ac9f39cd,0x8e6c4991470523d4ad,0x5915cab731c0471580,0x4eedb3f45c04d32ec0,0x4ad6e4cba72095eb3b,0xf5695be49582bd99d1,0x789114958ad25fe3ba,0x97cab4926d9a3fa947,0xa4d39ee94aa965a4ee,0x935e9d9b5dcab56a3f,0xd6026994294494a9f4,0x66ad9a68dbb12492c9,0x804d15566ba39a7eeb,0x91b148954a29149549,0xc9011c2fafd87ddd8b,0x54e02c999b0993dad5,0xdb2b7b77ad972404d2,0x4c69d300b21bedddb3,0x2df52e]) (by decide+kernel)
def stopd8_11:=stops 40 [0x3fd902087f900410fe,0x810ff680821fe09104,0x1043bc002087f82a,0x5f380410fe041271de,0x2087e09a82087f3808,0x2087e06782087f09a8,0x1045f0a082087f0678,0xe0e0821fc08464be14,0x3aa0821fc1860821fc,0x7f120410fc240821fc,0x821fc096043f012c08,0x948fe6c0821fc13a0,0xcc81043f8178087f02,0x87f340410fe048821f,0x3c3f83441043f81540,0x60410fe600821fc082,0x8104887f06b82087f7,0x41391fc201043f]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 253 274 [0x7404bc560268e01102,0xed82cd027002190d07,0x3cdfe5ba10d06ee69a,0x272ddb41de03cfcd01,0x7dcd809a3bbdce859c,0xc086c077c081c07183,0x2046869606943ae0b3,0xa200981f1ee1a4002,0x5c168013881a681a60,0xb3a5366fb0d3c0d387,0xd40be909c808d8955,0xe5b06a606a44b60d44,0x86a804e6046e4b6769,0x6c35515ca1690ed93,0x61ab813a0ecb64e1ab,0x83db6cd29fd808e27b,0x85b56c1ac013a9ac23,0xd6409d83611c9e833,0x78074c9cdd53970d68,0xcb3b0c844e6a70b4c0,0xb2d9d8644270d700d6,0xc31c1386ba5827715b,0xdd96cec31f13ab96ce,0xea1fd5db61af013c0a,0x1dd83600c16a01af8e,0x1d16d3436200590361,0x1b6ed9fcb087034059,0xaa009a1773a9e583c2,0x649b6e0d58b2797a85,0xa4e9c047032d1d0ccc,0x6403632583c43aeca5,0x601e32dfb775153b83,0xcc026606b25836502d,0x6d006ce2bf60b40e86,0x33b2fa86d47b0da4b0]) (by decide+kernel)
def stopd8_12:=stops 40 [0x3b80020877000410fe,0xc24117a08d17c0824e,0x4bb042b25f874822ed,0x9023f012dd97c0856,0xf7c6808fef80961f9f,0x47700f808fe042da5,0x80c117bf014e3b807c,0x8bf045ba5f9a3822fc,0x48822fc116297e5be0,0xfe4011a3f8a02347f0,0x347b880468f76808d1,0x8d1de0011a3fc172,0x6382347f023538ef0,0xcc82347e10182347e,0xfc0910468fe105045f,0x1a3f812c347e120468,0x8d1ec08354d1fcd01,16]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 264 455 [0x3c8041014b76deb8d,0x3d86d806d605ae043a,0x1102be835303510059,0xb406b0383571d0d500,0xdc06da5d4927472d06,0x6ba05b004f2009a06,0xb206d406e006de06bc,0x42b9534d809a00b200,0xeeede70134d64951c9,0xcbf2137139ed9eb98b,0x3490047350c68b0b5f,0x8e672fea1b880238ec,0xeec1b916ed9e2d580,0x8e8f5dd83732b9a1b9,0x6d6eddbbf0dd009e80,0xd8f6d0dd409ec08ec1,0xe806e604f8385b450d,0xebb386ea06f006ee06,0x54b97f3db5f6ec577b,0xfada7dce5f3662fbfb,0x404000a5f8e1bc91f3,0x5c27d2d27386f606f,0x80bdf85b2178fa61bd,0x9b5706fc5a386fa06f,0x21e01e502090bd1fb,0x37f0b86f606f4382da,0x81c01eb290de4ef9c,0x8303821c16d813f01c,0x5f8e5fdf437e038403,0xc05549b768f6e3db76,0x970e180e145427f023,0x2567c7b64bb0e1cf73,0x5c38903882bcaa527,0xa0008f4f5425daa1c5,0x71a6fed970e300e2c0,0x281f4fe73071c5bdf8,0xf0e3cdfdbf5c1ac81c,0x672f87165b0e20ae5,0x72]) (by decide+kernel)
def stopd8_13:=stops 40 [0x3b8002347f02e468f6,0xe08bd046a71dc0011a,0xf8bf822fc109197e35,0x488ef041325f96045,0xe501443bd814047794,0x47e922008ff005011d,0x961fa4012c3fc9100,0xc802a47fb62008ff20,0x8ff200911fec88023f,0xd022fc802887fb0200,0xce5f820b92ddd022dd,0xe9204b0f90578bf044,0xa1fa481223f4902f07,0x2787d862408fb240a,0xd240a71de009023bc9,0xb8fc1932408fc3c48b,0x1d12047a9205]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 317 504 [0x810095cb7e28b6f397,0xc31ae3f9cbe1c88140,0xa16b870e67f5c1ad01,0x601c4814101c902c87,0x4390358a1ca01c981c,0xe540a0cee6efaa2e7f,0x2feaac54f6543961d0,0xaa1ee1cc01cb82974f,0xe5d3542dc1c15ca8ce,0x33aac75ca837a1d1e3,0x1cc8e087c08080068,0x9d5439b1ddbdf8e1cd,0xbffeda1cc89803427f,0x4bf63470e70b669cd6,0x1c10e74f3affbb98bb,0x39a03982a2439502dd,0x6505bc47d439e037b0,0xda4e1d001cf8a5526a,0xcd473d4a6c2841dd97,0x850a00b6274e985be1,0x2e1350e844f7e17012,0xbe60278e8e9e765ca8,0x58f87460744773799b,0x8fc3f1e9bbd7bc7d3f,0x1a0d5aa69874817d6b,0xd818e8171011001d28,0x5074826ac39f0d2e1a,0xc3a703a63b8fd58aac,0x63c274fe72fab0fa79,0xd4a1ef9e5c7e386b80,0x4d04aaf65329dde82,0xb0ea44e57760ea00e8,0x6874807c3aa0db664b,0x591fbf2f6b6eefef8b,0x5c7eabbcf6ed5c7e1d,0x1b777011c76a87583b,0x856a355ae0b8cae81d,0x1b77787520750670e9,0xeed9c3a7145a74a815,0x15c3af0d9a1d701d68,0x43b21da61d892a61d8,0x3b3158a943ad133]) (by decide+kernel)
def stopd8_14:=stops 40 [0xc920578fd24082e4f5,0x11fa4813c3e4312047,0x120476802408fd1048,0xfc11c797e4814e3b40,0x2cc115e089dcbf38f1,0xe8008d04778d8822fc,0x6e08bf271045f92045,0xde0ac3c3ecb84117e4,0x45f82b138ef000ac1,0x3a0961fa17a08bf1bd,0xe0004b0ef680961fa1,0x3f5c02587e06582587,0x61fa2012c3f42f412c,0x2c9c768004b0ed0009,0x7f04e165f822092fc1,0x10ad9ee19b023ddc2c,0xd84023dcd24117ed8]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 226 942 [0x92ca54e99a1da049bb,0xb703b620ea776b61da,0xee80ee40ee096b8fc3,0x77bf0eecaf2808e3b0,0xf61dc160ef44e90ef0,0x364eee1df92bad0ef8,0x92aacd6abeb9eaacaa,0x1b54a5fa6aa492a234,0x8782078077cca02d93,0xef80eec0ee42ce6a5,0x112abdf2d9d4ecea8d,0x8807864aaba975261e,0xa4b695eaee5d5d4b87,0x66852773a1e28ad8d1,0x5b0cfa0f107550f145,0xb9d5272d83c603c500,0x534ceaefcea93a66b5,0x66d259402d82d5765f,0xada7ac05b1c5ddd494,0x4b6c89994ed3b55153,0xb2a7b07902574e878e,0x3402d81e381e489553,0x3cc130f2c761e512a5,0x7550f387079a59524,0x82f3aac887921ae0f2,0x251402d8eca1e801e7,0x6800d0a530535d2495,0x2d929ae3602d8aaa1e,0xa87a22aec90a99eac0,0xec3d3137647d6a1e90,0xa827bf4ddc7d56d53e,0x7aa07]) (by decide+kernel)
def stopd8_15:=stops 40 [0x8ef09b045fb605c8f7,0xf208bf20b045f806c0,0x8ef000a91dfa8117e4,0xdc347f70d045f82a53,0x8bb0ff045f918822e,0x181783dc51c115e1fe,0x77b20510ef60c811de,0xd045fad8822fc03204,0x1dfa0117e32208bf12,0x84117e08634bf00091,0xfc334047f820eb2fcf,0xe08bf3e3045f8fe822,0x5a97f3f23fb878fee1,0x3f82785f822b52f811,0xbd08f1fc104797e23a,0x490bd5c08]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 266 746 [0xc3d633ab2af9e3fae7,0xd5ad93ce1eb01ea855,0x98bcebffaba66b53ac,0xf5c761d081af81938,0x1a3e72f07ae39d8fe7,0x159ab5b397f3eaae73,0x97c3d81397c3610328,0x3aa1ec09c3da03d933,0xf60d43aa0362032a3,0x687b62619581f9aabd,0xa1ee96b6fad07b83ff,0x22dd00f87fed74beaf,0x98009e77be94ccab88,0xd4f8ab20f4edf5a300,0xd4fe3b804f106a013c,0x663b87bc2a1cd8482,0x6016c2087bc385abb4,0xed9055dae8f9cc5a4f,0xf80efbf0cb020f7c4,0x7c211b5695f7a36eef,0xf9f5af6ddae5fd738,0xae3e5fb27f3cb9f387,0x2eec047031a2c9f3ba,0xf65ec1f106c29ff276,0x5d50f94b07c807c677,0xd5ea6f41f0f98c49ee,0x3b637f6c29365951d,0x6583ea03e903e803e7,0xfb4f421f605c3ea87d,0xcb07e007de1b20fb80,0x407e27b0f7c0edc0ea,0xd8b87ea07e807e607e,0xbb05e81a15ec7b5b49,0xb2a2ead83f703f63bf,0xfe40fe00bd4c292628,0xfe80]) (by decide+kernel)
def stopd8_16:=stops 40 [0x2fc302e47b861008f7,0x27c5022fe6022be602,0x1811de003023fc502,0x7f393045f860538ef0,0x71104f0fe9fb1fce4c,0x7c15608bf0ab04f0fe,0x3045f822e32fc2ac11,0xbc654117e09c4cbf4d,0x8bf04f271de0013c3,0x117d3fa3fb8a8fee2a,0x3e5045eb8c822f5c5c,0xba23f9258fe49608bf,0xf8105197e2c6c011fc,0x47b820a32f98020a33,0xdcc022dcc022fcc300,0x20b12dd8020b13]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 400 311 [0x40f9c0ff00fec05182,0xee0df86b2065c7b0fc,0xdde87fc07f007fa2b0,0xe87e407d067b61ff9e,0x61f72dad0fe4761979,0xf828e158b96b5e9b33,0xb3d0f76e0d11e05cc0,0x84002c17b014906c25,0x480840204013bfb2da,0x66179014789f817401,0x9585ee052604b80482,0x13be7b61f00988065,0x5c4063d10141010544,0x68cf02ea07c1490ac,0x5020486c408040723,0x44604087a0f580dd82,0x10300f6c0f4c102cb0,0x77cf881e081c081a67,0x4803d80414039207e6,0x4103bcbe866005f004,0x2ec02941080877f62c,0x2207e807d207c677f0,0x66205f20528082408,0xa03f6158772570d687,0xffc962c414041303f,0xff73880a082a080277,0x3ea03e43be51058365,0xa87ee7a1990ac3f50,0xee8755105cb7bce203,0xec34c3ac151060f760,0x5760239676023818d1,0x68e9524a7575011c97,0x17d014a812e811280f,0xf53fb2e1b896011c56,0x41b2dec41a041925ab,0x4ce9aa20e160f72ea8,0x5f63a20e820c8e107,0x50cd8106870776066a,0xdbb672fdbcf9fb6796,0x9e54ed6f3d7973d72f,0xe1635829601bc0cedb,0x420154cc20f820f01e,0x4221d80b2583dc4210,0x70e880bf0b53984230,0xb442504242587bbbb2,0xefb95249adbbb27543,0xbf40a5c5612f002c9,0x809ad01641098f72a7,0x1389fb77ae71090108,0x7569e0f700de821402,0x8563842a04292c5dd1,0x2161dc32829a49d538,0x81ef020df021702168,0xa85fc05302b097c2f2,0xbca0e702e1b1819b9,0x252f283dd3d4eac3a3,0x3204310430042f0400,0xa08464b0f731794ec4,0x19c0af397cc9f3884,0x1b2]) (by decide+kernel)
def stopd8_17:=stops 40 [0x23bc108997e10608bf,0xc117e018023bc35d80,0xf2af045e953822f67f,0xf73bcac4117e9aa08b,0xee363fb8d822fc0020,0x565fb8ef6047f5008f,0x84acbeec084acfe042,0x6f8271f2fcf9c117e0,0x8ae3fa2b822fc47604,0x208bd4d7045ed018fe,0xf9a5822fd364117e27,0x5997c08accbfa05045,0xf041c65f822292fc11,0x5c7f097045f800510e,0x797c084bcbf4c31fc2,0x43665e8b8822f4109]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 220 1075 [0x724d52b05de6d49977,0x4ceed2916a76a71a5e,0x4b0fb38a2a92e9ef61,0xac72242ab209b5c9bd,0xe5b133d5de597d8c73,0x53aaee1170c4a24e24,0x809a05c9aa41b2a567,0x6fdad42add954f6953,0x3762a7013485aa4ba7,0x556d6d6fdbbb2a5ee5,0x6016c54bda3f5b5b16,0x78950c507a76016c2f,0xbcfed735a1ee6f658d,0xd52eed05a2b4a2e737,0xe83e74bf9c3dc3df54,0x5a4fd72fe015bf24f,0x64f64e72ca8c5a36e9,0x398b59c3fbf21fabb4,0xc8bf9fd907d5c64efe,0xf6255995ef3fbce5f4,0xac0ab7f1f2fd83e9fc,0x3e7f7e12bf91159ecb,0xf4f3a78e9376907a57,0xb9483507f397d7f4e9,1]) (by decide+kernel)
def stopd8_18:=stops 40 [0xf2ec105f97e11608bb,0xd2822fc0080467820b,0x41025f9298fe34a3f8,0x47ea8045ea80008fd0,0xfc1462fc12a2f40025,0x9f2bc00209f3bfa022,0xa500578d2800477800,0xe0094caf000894cef1,0x3bc005095e0010509d,0x11de0010409de00b02,0x476a80008ef0120,0xf000951da0012a3bd4,0x778008304778005e8e,0x73bc0028c778778004,0x719dfd00023bc00215,0x77415e5bd038fe0010,0xa091fc2bc2e4b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 449 378 [0x1ea0bf97ed9c1810b5,0x369033f0be9c4452c,0xe1ff09c447044603fe,0x4421725ba4aaaaf9cb,0x24822400c10422219c,0x1bf01b501a0822502,0xea81e681df022581c8,0xe22701ff8226822601,0x1245420e016889e3f,0x1d8f4a700922a1ce8e,0x302022825bad4d58fc,0x41c10bbaaa618181b4,0xa1169ed42280a83e40,0x439e0bafe1b581a501,0xb9ed4a8b569c501245,0x9ec99bd42c30402abb,0x581a196cb0c143a682,0x440dfc0dd8161b601a,0x44410dea10dc10400e,0x56e144522c9d311447,0x2a02298983e85707cc,0x5857744553b97f3ea2,0x72d0a68012c088ac03,0x12c8fcacd80a40445,0x6d034c03442bed0758,0x104590222c01c002c3,0x224022d92c45a2bc41,0x1700a6c088ac5a0258,0xeba1174540490f6a1,0xc45f045e2d0f754049,0xfe7118816230823012,0x94232014e02318edaf,0xd6f188ce08cc08ca1e,0x3f600a808d03ae3daa,0x3a00a808c604582fa0,0x202224823481c91685,0x84c01508fcacdb806,0x82c36e034d03452bed,0x82408d62fc46a021c0,0xdc0480054044a25d78,0xc70445d01841d3ae83,0xe6811b4115411b00c1,0xd112c11bc11b80e080,0x2c45f0470004b00622,0xc240da238818402351,0x7304582d11c854e9a0,0x5f8744740472030a04,0x23a8232022c81115c0,0x168616053c1ed423b0,0xc0ddc161b781a701a3,0x48e11c411b80e4c0e0,0x7a008ee4b56209802,0x1ca88e81d347b50898,0x61808d64b1178b404b,0x4792d0b84783b88e80,0xd01623d92c3c1047a0,0x11a411700d774f6a11,0xc0d1cb430d029f0e9a,0x8070806f00b0dc00d3,0x8fc08fa08f80828072,0x1200ee6f5089a08fe0,0x861c043de05ab3daad,0x4b0e7fd2448204813b,0x9080aac4832d7061e,0x33890e090c08f8090a,0x91209103a22712c436,0x2460e8916091406200,0x3c1048f048e1c2468,0x90047d0311045a03d0,0xcae1891dc43a049104,0xa801250124c1248116,0xc11f8125411bc0c4c0,0x24b824b01ef9dff113,0xb2d847f031403e74be,6]) (by decide+kernel)
def stopd8_19:=stops 40 [0x41a3f807212be82c7f,0x8acbb22b785dd078ff,0x78022b2bfb115976c0,0x83232dd77c7f22b9c5,0x252bdc8c7f00646578,0xe00c94af3258857b03,0x5bd0a8ff4263fd088f,0x171fc2bc2c4b73015e,0xccf0af0bf2ee8647fa,0x7232bdc947f00202b,0xdb2fd7847f00e4a578,0xe5aaf0bb009b657904,0xc016a95f43a3fd0d8f,0xd108ff43e3796ace2b,0xdcf8bf00e4e57]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 47 1176 [0xa9ae088c5c5930a9f5,0x6113887a995747548c,0x2022040220e55ce18c,0x25422a959571804402,0x4a2a631]) (by decide+kernel)
def stopd8_20:=stops 40 [0x7e29210bb1497c10fb,0x18524bba231fc52481,0x5f001492bc40a497e,0xc902fc7644c4b71d9a,0x11fc00ec95ebc63f8e,0xbc419396e40c9cbf46,0x75c217e7423f803272,0xbf003ae57901d72fc,0xda902fc6d4a15e36a1,0xc42bd80da95e8c63f8,0xe2aa10bf0036a578da,0x2fc50e017e28641f1b,0x8650bf143345f8a184,0xcbfa251fc50c813e2,0x19ef8bf0141f1dc185,0x61be2fc33df17a]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 122 1183 [0x60280310140ccb6776,0x1146de20f36d5b3b3,0xcfe7ffa844a3e4880a,0xce31cf9cee08f89dab,0xb21a6cd8fe1118e72,0x8b9ff18b95f7cff98,0x8c77f2f42a900b2065,0xa12155310550873172,0x29c4fb404d035422a,0x950cb8e1b4b9009a27,0x3b5acd53b393feb08b,0x2586535a52d9395]) (by decide+kernel)
def stopd8_21:=stops 40 [0xfe28f821fc3aaf8bf,0x24e3bc03e0877907c1,0xd874be2ed33df17af8,0x5f17e332f8bd1597c5,0xf8d1de21f1a3dc24,0x5f17e59f17e1caf8bd,0x28fa21dec0a3e3bc26,0x3f49107c7e8028f8ef,0x2e5f16ee9f16e4163e,0x2482e5f1eae893e3d4,0xc7e927cf0f90c49f1f,0xfa71da0093e3b44127,0x97f44e3f8058f8ed24,0xf75cf8bd5e91fdf15a,0x8a7c5fcc7c578610f8,0x291fc0067c778a7c4f,10]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 131 1195 [0x9a00a014b60164365,0x13412d0014012bcc88,0xda6023963009a1b710,0x6712dc12d8ce25a99e,0x44b80d1d512dcf096a,0x2c8f2c4b90fe1021cb,0x8e25d96304d12e8201,0x44b12e012f0b42dc26,0xdddb4d3e9ea2a6a897,0xf6c4be04bd25b17b69,0x3d8260025e9612fc4,0x1c29a260025f1adc1e,0x30412c416d9f5d405b,0xf4b8898409601b1531,0x2025906fdb17130c12,0x8a098809667a258826,0x44c705f44c60dd8b89,0x9860984097c098254,0x98a0988]) (by decide+kernel)
def stopd8_22:=stops 40 [0x57c5ed158fe156f8bf,0xc5bbe0a32fe8b47f3e,0xe55ef8bd7c1625b987,0x68c47f7c2565fd178f,0x9797ebce3f89cbe2f,0xbb08b7c5dbe1b32f5f,0xe8c7f0021f19ef82fc,0x57807292bdf2a2f4,0xc023195e028ccaf3a3,0x8ed5001f1da00b3e3b,0x9ec8bf1cf245d807ca,0x5f8e7b42fc73d117e3,0xbfa371fe8d47f1cfa8,0x7ce2bc00e795e0073c,0xc8e4274b7007fe578e,0x11cb42f]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 102 794 [0xa00b22731ada7694b5,0xe25d9a895c0b4c5095,0xa7ad804d13ca2a69fc,0xf3d93ce9b9312d8b07,0x25b825402521af3a7,0x82527425e02618260,0x265026482640031098,0x4020949d0996095446,0xc0d2756aa2660e0d15,0xd099c09744b1334132,0x4f6a2284ce1c26614a,0xd3a669821cd133c953,0xade84cf032a79610e9,0x2f6dc69a1]) (by decide+kernel)
def stopd8_23:=stops 40 [0x47257af78fe47220b7,0x971fc2d47fd810be00,0x9b0bfd888af65b0af1,0x215e1afb0af61b0af6,0x115fb0215c03615fb2,0x7eca392bf607295fb2,0xf615fb28ecafd88ca5,0xfd947e57eca3d2bd19,0x832e5785a8dfb02d4a,0x62c2bc96c2bc65c6fd,0xa457b6d85784eec2bf,0xa857b4d857ecf057ec,0xafd8f0af0d1d857ec,0xbed9c8af11b0afedb,0x20e1]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 316 1232 [0x1ae088c7c5ed32f593,0x36984e2e29793100b2,0x71e3eb30b022c8f98d,0xfaac29ac55dfcb2e32,0xe39a6543df172aa628,0xdae1729442b1ef92f,0x5996634836161553d3,0x330188b85fb0da3d8c,0xa9aa2dd58ba3f4b360,0x4d52ce4d5134ad1cdc,0x9642d1dfc803e239a6,0x7c436c80821938e9f2,0x89a46dda603309ed93,0xa3c44d237b209b4b27,0x1ccecea2c7c04f154c,0xa1249726ac7163fdc3,0x44dc4408b2398d369a,0x492e8e9e6749d1f28a,0xb1cb5e72918fe4de42,0xc6cc798a44944b8c9a,0xe5dbc4d24ec69c4dc5,0xec5dc48dbb3493d88d,0x2251f4cd1fcab51327,0x9715954d680662395b,0x3faa736e4f7431d34c,0x4fea9cd863aaed6e55,0xdad5727cb379a54b93,0x4e34ac0238695b534a,0x809a18ad114d52298e,0x12d4bb4]) (by decide+kernel)
def stopd8_24:=stops 40 [0x72fc41d617e4841cbf,0xc841cbf107a45fb610,0xe5fb410727c41d117e,0x408393e20f10bf6020,0x3f9950087f0a0d02f8,0x810fe694021fd41104,0x28043b8050087f50a,0x1fd48268bea01271dc,0x2347b08a068f66940d,0x140d1dc0281a3fa87,0xa05bd0dc5f503538ee,0xefa178bfa01725bba,0xbda05fb8a05f00254,0xf7a05b25f00a0b0ef,0x6d40ef09ba05fb6114,0x8efd540bf207a05f00,0xa14]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 139 1295 [0x9b4929f459309018c2,0x3c39efe7125ae4d273,0x826298b824acff9f7d,0x5bb2c533c98ee0fbd4,0x45480b218d8c901643,0xe96c90134b8b74809a,0x8d35d24804d0d8898,0x3fa11cf1c528f9c04d,0x9ea5d13e935377614a,0xc3e98e1a65d13e937c,0x203d803185d13c9018,0x4caaa7088c4a2a5345,0x2aed744f255ea2e89e,0x5d89d4e74d4a405b02,0x4462a939cb627539cb,0x4f8239cb627539fda8,42]) (by decide+kernel)
def stopd8_25:=stops 40 [0x2bc3fe817618f40be,0xa8443bd832a0778a3d,0x8efd140bf00ca81dec,0x3acbfa02765f00a08,0x147fa056a5f5218ff4,0x197c8d23f855d02fa9,0x7d00b12dcc502de805,0x4acbea471fc030a07,0xfe028443be815997d4,0x402fcbba025e5f5248,0x802bce9c7f0022819f,0x3bc005a95e74e379d3,0xa8ef500281de02450,0x41d03bc050f47780a,0xfe80281de028463bc0,0xe946f014038ce]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 172 1287 [0xb14940f74da9525495,0x743ddd0f757d149835,0x293828b8bd27f5faae,0x6e08a4e385abb5ffee,0x239a91b3ea156bf3fa,0x852503a7233df464e0,0xa3030480b21938a505,0xa322f49a0411a8a520,0x2e4c70f38a540a4c0,0x1344e614a814a408a5,0x47cfed38e15c9148d0,0x2c052b1ea739470f39,0xd00660522051c09245,0x451a1c2959adffb852,0xdd6a9747fd2cd80a40,0x14c014bcd629706922,0xa5a2988aba1eee14b0,0x148ee298846d1a4810,0xa5c01244b14c801040,0x8a66045272d26abb8,0x829b829b0614d414d0,0x330296829c02980297,0x146c718539158f1c20,0xd1474]) (by decide+kernel)
def stopd8_26:=stops 40 [0xb2be92c7f0012610ee,0xa57d278ff49a3f8072,0x9a7c16e9bb38af009b,0x4416e4d2d0bf5f11fc,0x8fe009a4af5f31fc9a,0xa257afa8ff4a23f855,0xdc7f2a91de94c7f009,0xaf005b657902db2fd7,0xff4ae3fd2a8fe01cb4,0x60499dcbf23f52c8,0xbca049a23bcb04997e,0x477ea0932fc0140933,0x995e12618e5f00093a,0x2798bf093c05f8a384,0x498d997e0024e21de1,0x10126678]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 82 1338 [0x997834c93f7d60c8ce,0x35f3822118944bd6b6,0xa23a3045c4688e8047,0x61440670c4198bc291,0x3f583f6608c631f008,0x68b5e03e0110c85b1a,0x3608989d9a02180218,0xc40d03d809a00b21a6,0x51b]) (by decide+kernel)
def stopd8_27:=stops 40 [0xd2be96c015e011acaf,0x5824cef014be5780a5,0x5211fc0024c38cef00,0x30394be185075cfe18,0x64be1858be1850b1fc,0xc6850fe185111dc302,0xf4186143e8614a87f0,0x88770c6050ee1851e1,0x84881fc006143b8614,0xf9b0c207f0c20b0fe1,0x88fe18c881fc308523,0x83c3e830c207d0c20,0xf8c2110fe18c081fc3,0xc605c96ee8616e49e3,0x42457920dd2f465e2f,0x5f001848ef13d245fe,0x4a23f8c70]
set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 237 1349 [0x1e018eb48c65e019c,0x3705df8eefb3407303,0xba46ceff1ca3eff5e0,0x1f315bc2d5781183a3,0x59700f8101184b73b,0xe557f7c8c4e28e4046,0xe8c7e02abf21c5c87b,0xd8f90e0219df756371,0x3b4457157c7cc7e52a,0x4d829b18a47e26e12a,0x955e491f8f094628e0,0x537d63900861be26f0,0x4dbc1d578b1fb7e3c2,0x2e010ca8907c8ba395,0xa462ce731e3e52944e,0xd497f9d53fd25007c3,0x8c738ac50271aa2409,0x7c0f24fa719a02880,0x96c19c4f263eefbd48,0x94eb5257b1942a53a2,0x6ac87956e1d269f626,0x7a2497887971a93365,0xe2f196c9188dbb165c,0x96a8225178dc48a26c,0x5526d822e550c5a351,0x2ed4bd560cb2ae5572,0x9594a653]) (by decide+kernel)
def stopd8_28:=stops 40 [0x9617a79617e302f4bf,0xc3bc4f5617f91615e7,0xe3a92fc864f17e0062,0xf11fcf0f897e2a63f9,0xc23f9e0e12fceac7f1,0xe2f5b1e2fc274f17a1,0x82f4f782fcf522f5b1,0x22f4f222fd91e2f4f7,0x42f4f542fda1e2f4f2,0x5f863c5d8689e2fcf5,0x5fb03c5f9e785d9e78,0xf3d10bf0d73c5ff63c,0xf0078bf3dc8bf1078b,0x7a984bd3d38af0078a,0]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 380 1381 [0x61610160c160016082,0x83728af827b4a2bd9,0x57d13d858605851316,0x57e0587258b061b94,0x81057f058705840580,0x3f4f5161c161890a85,0x25bae1c58813fadbae,0xc5802611c58a2da8b1,0xb1a043a7bf8b18262,0x8fddefc7b4be58098,0x7c58e17e9bb9cb0130,0x22f7c58f2387080987,0xfc6d37009804bc04c0,0xf3777aee4f961ee0a7,0x13b8b20011e0b0a1b4,0x9e1ee4e5873f77b859,0xac71650b262c982c90,0x2cb15c7e9fd459513f,0xb516640f16600e2cb8,0xc496166c16680f0e9d,0x674167001301628762,0x9847167c762cf161,0xf8efc7343a7bf8b40,0xb480b460b440716840,0x4db45a605a52580980,0x5a7138e1cdefa76ab1,0x2c8098fddef8b502fc,0x13016ac16a816a40e,0xf70b58474fea9cda6e,0xc98ae1fcb16b816b40,0xd791c5a735ef0f369d,0xb105b0058e2b9b7262,0xb106a9fb008e6ae145,0x2ca89fae6c7f18b180,0xdc71688b0b3a0b2c6a,0x2382d806c5ad05a92,0x5b405b305b200982c,0x8e5b5b27d45b605b5,0x5447168cd53f5dddf8,0x700b6e0b62078b5c0b,0x82d209d3961ee1d38b,0x45bb2c1d3a62dd02dc,0xbf8e2d282e7187bc7d,0x2cb898b7a47f262de1,0x607d45bf05b205be2c,0x3961dd1648707d68b6,0xb004c05a605a705c01,0xfab879b747745b405a,0x6dad0b260b223bbcb0,0x704166c16640f16183,0x2da8e1710170c17081,0xdc026002602df82db8,0x42c98b700b6c3839a1,0x11c59]) (by decide+kernel)
def stopd8_29:=stops 40 [0x92f4f2ff97a43278bd,0x787c4bd3c2a65e9e3a,0xc5e9e0e12f4f1d597a,0xb93cf0bd0c78b90d13,0xbdec78bd6078bd3cf0,0xa20f17a7a217a1ae78,0xa00f15a00f17a7b917,0x3a1ba5eb978fe7a715,0x57b40dd2f4376917a1,0xdd2f698c374bd001ba,0xdd2f5cbc374bda650,0x5806e97a1baf0bd0d1,0x17a1ae1ba5ef60dd2f,0xdde45e880dd2f43762,0x2b4006e95a00374bd0,0x184125d86ece]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 236 1477 [0x907e4396b5c7e9f4f5,0x3ab4bb589b643c3a7a,0xf8e6874f7f24c804c2,0xfc9a0260590e401f1d,0x9009e2fcbba71c39bd,0x721c97e026098fddef,0xa7f54e6d3700981779,0x9b4e4e70fddc87b8a3,0x72640479512afa87f7,0x47990f298811e5949b,0x4ea9fb008e4bae5c40,0x589ba8f4639649849f,0x2a7d7390f20260011c,0xd12498e69202396d6d,0x9b8abee7121d396663,0x3fb9f4c7d4ac1e54e5,0xfa9744ad1d6253cf44,0x46944924e38775dd10,0xdc7a21e492e3a90130,0x3722d3a3a4404c1a32,0xa4aa7395695a90fde9,0xb804c004c2639cf448,0x3177114944b83c7366,0xecd8c5f2edc6b669ce,0x1edca72aa846dda72a,0x6d4a7]) (by decide+kernel)
def stopd8_30:=stops 40 [0xd2bdb0c09d3de99c7f,0x66c30f3181e65f6409,0x9e97edb215e6d63f8,0xbc26c617ed840c3ddb,0xea185fd348fe01b0c3,0xd22ff2522bc678a47b,0x8c0c72f800ca47789e,0x1472bcda47f181fe5d,0x3fb2782bc30cf0798c,0x920bf18c911de31942,0xfb0c3191f630534bf1,0x322bc63064778c64f0,0xbc632887789eb22ff2,0x80be198111fc006323,0x45f8ba8fe2ea88bf19,0xcd05f8cf]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 304 1538 [0x728d6d423edde75b17,0xc124ed1adfad72ad52,0xc4c590f6d72ad3fbd3,0xe1371c945621e594fb,0x51f092a688627168eb,0xbc6a3e13912189c623,0xca8a35d556d4223168,0xe4d36cb21cbbedee94,0x42f7089c43c3a7f528,0x847bab4f53887b83ea,0xabdd823f1251b7c1c3,0x5247547bc2895f2923,0xeef1acdbdde14a92be,0x9b3d847518abed3fd3,0x51ca2ece36fc9bc280,0x8a0eb810a0de6b44a2,0x7146fb69841d72d937,0xf8961f45926100f80,0x7140ec02c7cff48b90,0x2026c96dc80a369131,0x21b03b43790140ec86,0x870870f7f20e0219fd,0xe5e52c556e9c403e23,0x3b657b78f6d3c39ef,0xf0068cc80a6f1425d5,0xc4bfa4e2100f807706,0xae378bdf363870f9b9,0xdc37995cfcd01b8083,0x9300b22aafbe45d500,0x29bdf01b826f8e412f,0x5a804c3be16f35eba2,0xac804f004c09be3873,0x6f013026f8f90e4524,0x1e97e12328dda14832,0xd7f2d53ed122e8dca3,0x325]) (by decide+kernel)
def stopd8_31:=stops 40 [0x2bc622787d861888fb,0xc447789ea22ff222,0xd65fd358fe31a403f8,0x30c687d8c6950df181,0x2fda08b97e31a3c3ec,0xc333543fb2342bf234,0x3291fcca6a17e33317,0xfb0c32a1f6308b4bf,0xfe4a857e4a85f8ca8f,0x840c3cf206895eb6a3,0x5800c30fb0c3391e61,0x88fe1864e3ac006187,0xfb391785de478579c,0xe4e3ac00c78758018f,0x2bc605896e60616e31,0x9eb02ff230]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 285 1576 [0xa18d0361c62f0adc7,0x11863725b7fe92ee8d,0xe1907bffd26850c60,0x8258a9bbdf18d45fc7,0x9bc29e31699f7cbc63,0x84051bf431b01c6310,0xe4d96ad8f2c3e6e31b,0x68d6a31d831d0dee18,0x6d3b6587d1631e1fd2,0xa157fd7b1431c831e9,0xbfc9dfdb18f00f63a9,0x1c36fa5fea7d7a971a,0xc7a6b2e387b9b0dc9f,0xdb857393c3c63d1d70,0x18fc33e863e2dc7c,0x420641004d1c2aae19,0xc961efb61e6dc2b86,0xd378a322832201ee19,0x904b6117e24201f067,0x5064223f6917519101,0x1361b9c2863bbd2464,0x7a0c8c3863d35163e6,0xb52ea6dfd5ab93cd8c,0xc64806472327ca7ddf,0x47153e137e50719248,0xe933aa39bd432517dd,0x31b911192cb7b1889e,0x64c2faa8e04d81c5c6,0x64e064d12261a7b24,0x4194819448c650064f,0x9ea9be6865323c7192,0xf7a0e1ea6df1518784,0xbda838293368dda36,0xb11c31954809e89195,0x35e95abf4f34deb432,0xa55be4f24a72f68cca,0x432c832c018cae3c56,0x632d0b12f53c526de7,0xe32d032b92c21d38,0x1196]) (by decide+kernel)
def stopd8_32:=stops 40 [0xda3fe4ec578018c0ef,0x5caf1022e5ba128ff4,0xb8fe1763f95b8fe004,0xafc910af0d7c8578d,0xd1b7215f9054caf019,0xbcafc88de57e42b72b,0xe4a712bcdb7215f929,0xd8df902ecafc87f657,0x42bc6dc6fc836e5785,0x4f89ec42ff2722bc46,0x3221de308a4bb1027a,0xec60d997e2e230bf00,0x20619e5f63f8c0bf2,0x45fa8185f801858fe0,0x30b1dc3ea3f8c5]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 320 1359 [0xa70871964010c17bc2,0xee16a196cf61fa98b2,0x5d215a196c77865c2d,0x760e9c719701978f46,0x2626175c33006197c9,0x1c9c78e04981e1cd81,0x407f633081c6380625,0x5c1cc3fb86d1f5b0cc,0x27033203318330017,0xcddfe3ea3308ef061e,0x8ccc3a332801f11c21,0x321280980406413c3,0x5c708ccc1a33403338,0x81c31c049066a06692,0x41918ee33603358020,0x2fe3873462a03df19b,0xcde4b1466c1def8cdc,0x8e333868cc4583978,0x9cc19c80f4f19c419c,0x81cc3fb863eae19d01,0x19dc0bae0e33b033a,0xa17278719b419a419e,0x8e0f19c88e1c0930d9,0x7a022c386c57a1c33c,0x7c0617060b03c67b06,0x3f91c67e0679067d06,0xc833783340e0e34003,0x9e47071a081a048e33,0x2c306034203419ecd1,0x39f7f7a87d467e0685,0x647852867e1dec60e0,0x8851c368cc40be00b7,0x91c16f41a1884e822f,0x84212a4ed1a0c1a1c1,0xc000be60b7c4784686,0x648210af61a618d0a0,0x417d016fc1a2083e8,0x1a2c1a281a24184018,0x68d065c2319241a30,0xb1c68f004e068e067e,0xac041d5681180c945,0x2d8c4c0b8000920d20,0x693031a48b46910663,0x3321e8b192c4e0dad4,0x506942d832abc5611c,0x972d154c1a58747c69,0x2a03261ac073069806,0xe34e034d834d034c83,0x460344034e95]) (by decide+kernel)
def stopd8_33:=stops 40 [0x3bd4001877801920ef,0x20cef0033d1de0062a,0x17657801918ef0030,0x18778fa8de007d4af0,0x32b1bc00c0e33bfa00,0xdee6210bf1352010fe,0xd2f44d4817e004d421,0x1352bdcc47f13509,0xff321085f86790087f,0xef0cfa810ff6819e10,0x98fe19e40bf0019e10,0x6425fb998ff4ea3fd3,0xe13a19e5e9908fe19e,0x445f867f82f433fc17,0xc406797e19f50bf0cf,0x38af0019e57800cf2f,0xa089896e19f]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 238 836 [0xf02e083110100f826f,0xa34481197416326834,0x400920d3e0d2e068c5,0x83501e8c9c0d3c0b8,0x6a22d1a2856024835,0x82e181a381c6a406a3,0xf1a2c1a94197816327,0xc6c071aa01a9c1a986,0x61f458ca00b880d300,0x81aa417e81a641a309,0x1a681ab01aac0871aa,0x801ab40bae19f017ec,0x8e0ff0cf81b1a941a,0x63869b1c3468357033,0xd380d1c0caa0ca20d3,0xd5c0ca40bf80d5e0,0x4e91c36809c0d1e0d6,0x4471ac4361b822fe83,0x86a40cac0ca63838d6,0x806a606a85c341a912,0x9c02201a4128088008,0xacc0d5496e1a35db86,0xac0d681bef1acc7531,0x809c6b50d0d5c77b86,0x6c4a9a70140355a602,0x86a54d3cb9421cd08d,0x59b0140cfbe54cda7b,0xdcaad33439bb0fb869,0x8d6e3bf3bb8693975c,0xeeda8d720d701beeda,0xf9d8d746fc5ef943db,0x403432da35d9edddbd,0xb7589682b902bb9b01,0xb03cddc35de587d2ab,0xd696e1a34db8686b]) (by decide+kernel)
def stopd8_34:=stops 40 [0x8563f8a0b42fe9dc7f,0xeb47f36f1f400a095e,0xf21b1fd8246f3ad1f4,0x2325bb41192fc86c5,0x1a3fb058fe00464af1,0x57d42e52fda17297ec,0x10fe0c32810ee005ca,0x10ff0c36410ef0c320,0x10ef0c3a810ff0c368,0xc817e18650af00186,0xa17e186c8af60f1fc3,0xfe3563f861d42fc30d,0x6195e1ae18657a398,0x19b2fdcd47f32d1fc0,0x1d52010de443365fb2,0x3aa409f]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 216 1724 [0x97b64a2f61fa9fa5c5,0x624fdb178acab8a25e,0xf53214d97ac429b4fd,0x7d4c85365eb1786212,0x119897bdbe9d3138ac,0x4bd2dc2922e68849e3,0x2170c4d4c9c6e65b1c,0x2e80e813a620780342,0x2e83c0579bdcc46346,0x723764e310eea7c982,0x609a4710ed174d5890,0x3e0131beeef337dcd,0x90786d99ad20e53366,0x9f9843927870da5e42,0xc4074133079619534e,0xb20980430db6c1fd90,0x23f008614b0ed156e9,0x4387ea9dbd87944074,0xe10e9e6137bb100c60,0x4b634c3120]) (by decide+kernel)
def stopd8_35:=stops 40 [0x5445f8eab22fe9e47f,0x85f081d527e9ec7f1d,0x29c21dc57e10be1ad0,0xd9a3842ec564217600,0x2810fe2c10bf123085,0xed0a043fca22087790,0x87f002810ef295021f,0x842f8a0eb843f8a420,0x23087d07d94087d072,0xf8b042f8a16087f141,0x43f8a22087704c842,0x2810ee295021fcd0a,0x7c00a043b8a0488773,0x5087f07e842f849421,0x50877052d4087f340a,0x11043fd910087f800a,0x202aa10fe210021fc4]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 269 1346 [0xb7b772ca6865366853,0x346e30c0238fcd4a56,0x28dc82bdf28016027f,0xecb4680f80dca3a5bb,0x6c946986e60db4b755,0x729b250dd20dd00dce,0xc7df2bba71b98efba3,0xac8f9d938dd406e74d,0x5010c71b1ba01bb01b,0xdd00dda39d1b8cd8ea,0x770ecaaa5b3a02c868,0x43497a016431a37783,0x7912c6f10c37816016,0x746f4238de60dde1a3,0xa37c037b861bd81bd4,0xf21a3798e96ce80f81,0xdeeabc6d0007c1c18d,0xd661bf01bec346fa1d,0xdfe0dfc4b1bf401f0,0x7010c03e03800680e6,0x8071c0c3470200730,0xec356dc9afef80860e,0xc43761a1c189638282,0x1c041bf41bdc1bd01b,0x64e38386ef74eb93fb,0x705051c20af346d11d,0xdfc6c1402706b86f50,0x6ff35fad7d8e124b30,0xe46bd55ee340430574,0xc08700e60df00dec0d,0x5b7b1c141c28961dd1,0x1c341c301c2c740593,0xb20e1c6b700b20b6,0x200e160e1e00f80e16,0x34e18e1e00e60e1c0e,0x3b27dff65a00f8df2b,0x981b945f8e240e223b,0x71415b804407130d1b,0x1c601c5c3471607150,0xe32009a00a04b7675a,0x49d0]) (by decide+kernel)
def stopd8_36:=stops 40 [0xbe205821fc31610be,0x5810fe244021fc3721,0xc402523f9b10087f10,0x87f104410fe644021f,0x9c217c402443f98100,0x3210f087f135842f84,0x85bba085b887a2087f,0x802410efbc10bf0b90,0xa3f805810ef0bd085f,0xf30c8fed827421ef4f,0x85fb61010f70f3085,0x7f4fe3f806c10ef09b,0x948fff01291efa821,0xbe5b71fc004a477b4,0xa3842bc3fc217618e1,0x7eca1043f9942087f8,0x8bc21]
set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 169 1818 [0x956d135c03c0590134,0xbba01f0c80f83a5ba5,0xefe9dd2317a34e0d65,0x87807c381c73e26d34,0x2bf0fd72e37bf64e5a,0x7ef525490230355a62,0x60134cbbad8e2a92ec,0x730626fb0134365eb,0x54ba8c4c4698a26918,0xba8ae29fd2a34ae3e9,0x9bfaf76a5088c7d2a6,0x57534b54e45fd1af72,0x4ca5a8c5de55ec4d6,0xbd6a77a84462514891,0x756e8c5378dbc9049,0xc57b56ceca3120058f,0x5ebd4b6f7fd240d2be,0x8dfc21a0c1f5abd901,0x981e1021c0d6faf077,0x2c97926]) (by decide+kernel)
def stopd8_37:=stops 40 [0xfb24410ef64e6e10fe,0x6410ef14d085fc8085,0xe019043bd9048877b0,0x8ae4bf32f1fccbd117,0xc08821fe5a28821fc8,0x85f60085fe04410fe,0x877e8085ffa085fe0,0x68e6610ffa811fc022,0x2fda40087f348010ff,0xbe7fb43e9087f09d84,0xa810df0eb085fb4089,0xecea043fda04887fb4,0xe997e7663f9d9d42fc,0xaa043fdce6a043faa1,0xbecc10bfcd5021fd9,0x6e60216e45a10bfcc1,0x2c421]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 267 1235 [0xa96db78e721a402c86,0xb4cf45b7a76fbcaaf5,0x39d1aa7ed86561b411,0x60db60da80a01f164e,0xd1cf400f870e780e7,0xf1438e7c5e341c04e,0xe740e4c5e15280347b,0x77d5e94137cddbc268,0x7f639f839e81c3dbdd,0xa012874e381839c928,0x40c1cd1d045639c83,0xded46b009e100b2187,0x5de7468adf3f1b9cef,0x3bf3f1d081c445669a,0xb25befaa6987430712,0x9ffb1d141d1035580,0x904b30e8e0e8c2b1ca,0x503a482b7d9380b20e,0xbafebf4e382837403a,0xd22fec394038892cbc,0x868e963b54f8e0c0d,0x3a403a18ef376f363a,0x1bf41b946f1d2c0f0e,0xeba06a4c6b31d0d3fb,0x74c004d004d037fe9c,0xdf64eadd1cd84c50e0,0xbd3fa8e9c0e9a5bd16,0xf6af52e2b870706ea1,0x94da717bc74f073a1d,0xbb778ea0009a27018c,0xef54751052ee1d3c71,0x75306eb031d481b74,0x15aa18ea80dd83804d,0xa8026836a92edb86b4,0x3ac038403ab83ab03a,0xdd6046d6056f4e3ac8,0x245c6a5d456fb0e100,0xc28d1d681cf81ca41c,5]) (by decide+kernel)
def stopd8_38:=stops 40 [0x1fc0048877806010ef,0xc20d997e2e210bf5b9,0x31fc0080867840bf2e,0xc016087f002c10ff33,0x5f80101087f040812f,0xf015065784545fa808,0x95e66600af3330010e,0xab2bc00d5843bc0542,0xb043b80160877801,0x40421dc0020409de,0x77a80010ef012021de,0xc21de03d043bc00454,0x10ef001231de0020,0x5f50e3f80081c677f4,0xfea2c7fa891fc039d9,0xd861ad2eea3c7fa8d1,0x1ad785]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 277 1790 [0xbed5843871d6820138,0xe6a875b073a3593b2a,0xefb4c75c398a4ee0cd,0xe8d931c44f2d52f2f4,0xebe0e680ebc72b43a,0xc600860ec40ec20ec0,0x79b71b5ee8e170668e,0x4102407c0d01f0f66d,0x4f616d34073007c076,0x838504936f295dad2b,0x3964e1e39f83b303b2,0x5427d17687ea3b403b,0x4769075b393aed28fa,0x1db01dac1da80b048,0xb783b703b68e9ae01e,0x40eb019c36df63b803,0x1e963b9928ee42b1dc,0x3c03ba03ae885203a,0x77607753b3a08ed85a,0x68ef20ef039d347770,0x3a03c03bd83b583bd0,0xd077c392a1db41da87,0x7800073077f077e077,0x407830782078107020,0x7c075e07860785078,0x807710787007300670,0x4d3470f00730789078,0xece876f1a261245b78,0xb078a073d0387bb92a,0x78c0d566fdb475f078,0x8100160778390aec68,0xf1e0f143878e078d07,0x221b1e403476003878,0x34c148bb43c38f240f,0x2671f5d850ee60ee03,0xe8b6f363ca068ec20f,0xe3a581e1c79607951d,0x194d23b103c103bc8d,0xe101dacac90e3cb83c,0xc1d8c1e641e141e601,0x765f7d8f342b087010,0x5dfdce1e4c1e2c1e18,0x1e6cb7615d6dc2f7c,0x2396c51e7]) (by decide+kernel)
def stopd8_39:=stops 40 [0xe2bc00d695e206b4bf,0xfea447f2bdf05b8d6c,0x87c7f2bd105b95eb42,0xd115e8fa3f802bd2bd,0xf007d6579f5c42bcfa,0xc42fcafea13e57f48b,0x4e79d4a8ff5263f95f,0xf505397f52e3f866c1,0x9cbea991fc0053d23b,0xfe0f31470a72bc31c2,0xcfba9d1fea6c7f0c14,0x80a73cea7c7f0cd029,0x60a73ec3053f23cc30,0x53ce3ac0060a73ac00,0x53c43bc0053bc3ac30,0x3c29c6ccbfaa11fc00,0x80a73]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 87 1947 [0xb0ec2bb3e70f3a1593,0x4463e2f764cbc197f5,0x2e0db0e3dbef84ce70,0xef7ffa8a1d5c5ac70c,0xc2f7c35423e310a312,0x61178c7b651de22b9,0x4edf764c31f5c629b3,0x18946b168fb]) (by decide+kernel)
def stopd8_40:=stops 40 [0x8fa57b9e802bdcf47f,0xa491760029c38cef00,0x58fa3963f874ac2ec3,0x3965d8d08de4ba3e8e,0x24ba5d8748e59721d2,0xd23425587492e9721d,0x17611a2b25db9f8fe1,0x564bb0ab1592ec566c,0xea947f73f1592eea8c,0x89895f54e3fba1312d,0x705f5558ff5523f859,0x22f7e5e2fd8847f131,0x1ea48bf249c25e8e89,0x8c7ff8e0be01f091de,0xbf1d1585efc0bd2fd8,0x1f161de1eab0]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 155 1956 [0x2e38b1f0d790617fee,0x6cac7807413bb0bac2,0x1d011b478074793b6,0xe1b1fea8074147846c,0x8f00e85896b626f5f0,0xb0074147846c01d056,0xebe41cac7f9c4ac512,0xa3f50c83710c19064d,0x60c6360cc1f463f537,0x6cb3e1bbb07b155deb,0xfd6ec42db228c732b6,0xf83732d214a26a47ce,0xbe45776c223128a455,0x8fa56ec3123642aa9c,0x44621ba0514897a514,0]) (by decide+kernel)
def stopd8_41:=stops 40 [0xfeac47faaf1feab47f,0xe895e00744bfab31,0x7095f56a3f8e8ce2bc,0x7787ab22ffe482fc02,0xf6251ffe602f807c64,0xd5117e58288aff9a0b,0x65fd5b8fe03e223bc3,0xb05a17ed05b4bff81d,0xeb509fab91ffe662f8,0xec7f6271fc03a095e1,0x695e005b4bfabd1fea,0x5ec523f8b6ce2bc00b,0xc607787ab02fcb0581,0x8fe1ebd89fabf1fc07,0x582579db]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 173 1984 [0xed9b4dc1217be1177f,0xbeee4c50da2b850fb9,0xef7b251888b0f7cfe9,0xda41cc5dfc50dae70a,0xf7c85b47f6c222fae0,0xe1188bdfc8c6daff22,0x2711562de4138e76fb,0x7e86d14242dae08846,0xa1bbb0b6dc2b9d5fdb,0x53873610eda72148d9,0x85f10a41ba81088451,0x7d7eb69c3eb6620ed9,0x8439b18ab6fe16d208,0x115d6b62844d802c37,0x8ae00dcf1b600dcf26,0x1e00dcd7e0]) (by decide+kernel)
def stopd8_42:=stops 40 [0xa2fc007a91e003d49f,0x7780f920ef7431ffe2,0x3d1de03e2a3bd400f8,0xf918ef01f020cef01f,0x7a01d0caf0076e5780,0x2080cb7ac11fc80c91,0x63f802032bc80f916e,0x648ff58e3fd628ff58,0x97e332b0bd199245ed,0x999c57801992bc00cc,0x963f882b42fd8b47f1,0xc8b71020a5bd668ff5,0x801052bc008297e20b,0xad11feb3c7f1059c57,0xc623fb178fe00d1caf,0]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 162 1987 [0xb5f87d0331f24f10ae,0xfa40fa24691375173,0xdf0fac0faa0fa80fa6,0xd0dae1530dd81f5c16,0xee5a3e883e68ac7d83,0x51f602880920fb206,0xdb47d2004907db07da,0xf9c2b1886f00fb878,0x807de3c28fba378fa6,0xc57afc2da3ea01b47c,0xfaa1b00586f0871f7,0xd70fac0fc40fc20fc0,0xacd806e0fb40fc605,0x31f908fd1eef3bc3f1,0xd8bed308b1c51f908e,0x3776f07c1f47e51df9,0x62db1f9c147e60de7c,0x8e1c282bb8e6c21db7,0x3860d863ca2db1fa0,0x3f4011fa8147e907e7,0xb9e4fd8fd60b1f517c,0x3f6001]) (by decide+kernel)
def stopd8_43:=stops 40 [0xd2bda16e97e40b74bf,0x5bed0bf2df2857802d,0xb7caf7451fcb7d815e,0x8cf345365fd698fe00,0x4917e122409f001226,0xc661225f848ac2fc24,0x917e5363f84894d97e,0x91ec4f848a22fc245,0x122478009127eb547f,0x7f944468ef2c68bf00,0xd1fe00a1a3bda1434,0x7f5ae3f904468ff644,0x2468ef1048d1ef78d1,0xa2bcb9cd17d5b23f80,0x45f2de8ff5b63f8599,0xbd345fb83]
set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 172 2027 [0x8a997b73efef500dc,0xfadcc29ad200dcf6b2,0xc72e1fce2fbda7e17d,0xdfb8e32f483871de8f,0x3ce51fd94f3917d979,0xe7d907dfb0fb9ed87d,0xc8ef044a3efd863fad,0x562f18e2371ce8941b,0x208eeee0201e6e59ce,0x6312163fa41bd06207,0xeef3722f1c1c823fe1,0x1f514586f67bd07948,0x6915fe63ea01f00e41,0xec83882df9d90aec3b,0x485f83892b9b4fb3e5,0x505ddd85d6dd85189c,0x66d22f3e9d25d5761c,0x2f9b]) (by decide+kernel)
def stopd8_44:=stops 40 [0x2fc02c3477885868f7,0xfd6e8fe0191a3be41a,0x7e8345fe0345f60345,0x8068ffadf1fc022347,0xfe1d668bf13b345fb4,0x3fe6345f66345fd708,0x5eb947f00c0d1df5c6,0x39345fd738fe23b1a3,0xd1fe8fe3f801068c71,0xe69517e68204bf0058,0x6a57a3f802bc03a395,0x58d1de01d14af00c,0x7809068ef0068204ef,0xd1de00d2a3bd400347,0x518ef0010668ef01e8,0x749245e803]
set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 198 2061 [0x8c08d27c40781c585e,0x12287d60720153f483,0xa231c52f8addc0f286,0x4454f97c8fc52f9444,0x242231389b48be2e8e,0x5f7c985b2178fa6dc8,0x3076fdb79c5ce2fc48,0x1c716f5b76fdefdac5,0x2994b53b6d314fa3f6,0x37dd6c141c801bf197,0x9a3fe8e176739a8f47,0xdac821c881bf8297a3,0x73ceb88a6b5aa40373,0x1427b806e78aa2dc03,0xa7dd1c870447f64380,0xdeadd3d4ab0c7f6c55,0x2f4de7dc1c00a92e52,0x2607062a4c7fc2ec45,0x9579f2f744a392887,0x500e10589789b55ea8,0x2613956917def4450e,0xf7443ac4fb58b2fc5a,0x3a2dd15892]) (by decide+kernel)
def stopd8_45:=stops 40 [0x22ed38d617a4938cbd,0xbc919a95f5d23fba59,0xd13e96f5d63f99aac2,0x4297ee09f4beaed1fd,0xf0fb845f8d7c22f4a0,0x992fc5fe117f0848cb,0xaf2888ed1af2c5fc20,0xe006bca1dee9a50bf1,0x6bcaf74d1fc6bc817,0xf0e51d72f4e84a17e0,0xbf0991d72fc3ec75cb,0x2a23bcb07297e2f250,0xe53bca072a23b4a07,0xc5e4394bfaef1fc014,0x95115e40394bf1791f,0xaf0e58857b00e52bc3,0x394]
set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 247 2094 [0x7768f00e8776b47cb6,0x7fa5b158ad1e6c7cbe,0x8aa9d54f1e31f27ac,0x1a0048025f63550bb3,0x12050aaeaa0cb24c0,0x6e142a18c774c41573,0xe60cb155dfe3957840,0x73087c0aa676397c25,0x675a60c754fe10148b,0xfe601243fe6680a45a,0x31c2ae6e0b9b872a18,0x25998638a117406e06,0xa419301488e1e1a8c0,0xa404fe6b5d980c800,0xa1cc01a08d1dffef68,0x290101f435a68e132,0x2c3271c0522c64e3ba,0xff3d2abbc05234ba02,0x4c052143abae8d4e39,0xf262969811638b38e6,0x5301043667f8e02911,0xf0a48a64635ff4d525,0x4c1345ca00d031522a,0x9b34203307109a391c,0x1dc0521da95107d1c5,0x6a93578d1bc1d2a0d2,0x8f2e5545ba0291]) (by decide+kernel)
def stopd8_46:=stops 40 [0x5f87d96d97655250b7,0x5111de77250bf0fb2c,0xc0a1d61f652a1fe1f6,0x7d943bdd3ca17e1f6,0xa17e1f6d0bf3b91fc0,0x5ee9e3f87dbc2ec3ee,0x44bf1232e52ec007d9,0x961232fdd4ca17e51d,0xb02824675941234477,0x98feea23f802824677,0x5e1848cbb202465fba,0x1285f8bf962fc00919,0xf2910e717f2888ef48,0x5fca1de27e50bf17,0xed0bf4811fc5fc817e,0xbf002fe5789f8fe2f,0x582649f29c]
set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 211 2108 [0xb5ba31311b2cc1904d,0x36613470da1023052a,0xc7013852eb2e8639b,0xccdf734b52a95e75f6,0x4aa3759b75d1cdb9d2,0x130d53b01060404e1,0xe4c04c0bb87958dc72,0x89a1b862e4ca267106,0x1c27f8ee7478e1ee67,0xf1dc52cc1354da57bf,0xfeee3d8fe2c74d4da6,0x20c708ac95e6f9b71c,0x18e12f37a5f0100ee6,0x6cc50190ee6863978a,0x3e9798251f2fee01b8,0x52fea0201ad3c03702,0x2001cb89974f24d3c,0x100f1279db340373c,0x14587cdc3980803735,0x6e7b58b09b56dfc51,0x4405203e76d0148088,0x3063b8075036a]) (by decide+kernel)
def stopd8_47:=stops 40 [0x62fcb04097c58204bf,0x58bfe03f96e05f8e49,0x88d962fcb08897e3f2,0xd60bf08d2c5f922c5f,0xd48bf6c58bf2cb0bf2,0xcf0bf0c58bf2c88af2,0x734bf2d10af6058af2,0xa04c99e5026511de50,0x9a1325fb1d84c97e00,0x88af201324f8e68fe3,0x84cc42bd804c95e132,0x877902888ef0013247,0xb1e8fe40a443bd8102,0xee8a16e53717d5e23f,0xa223bca5e2fca13395,72]
set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 335 2125 [0xb4fe116ea61b42e8ee,0xa40b2740520203a86,0xfe576021c4c0750368,0xd60556bbca500a4393,0x14c05225245aa74b4,0x6b585d201d42964029,0x9fe555e8d71fc2e55,0x97700dcee6388554a,0xe938016020201974b6,0x71a12af304fe7f20ba,0xcd1fc84daf3f845cb2,0xf707b9006e04fe609f,0x42abed4c01a0070327,0x839215848b57e977ac,0x2400d05df12ac865f8,0x200127006e10409112,0x53adf762890e2b55e0,0x1010096674b5acb58a,0xb1cb2420201ac08432,0xb806e3b1f59eb16a35,0x1755ccce080c81a387,0x20036068f94e39a18e,0x9600d81a64c04b3203,0x9300f88eb556334680,0x166468eec809600d81,0xc0700c2e59a51ddcbd,0x63b400d01cc8101904,0x4d945cb01c028e6b75,0xd22600dc8e52cc1724,0xe68080d4466b46231,0xfe4c595bab1da37b6a,0x2f5200d003812aff3e,0x73021063ebbe9e6762,0x3e601b9ac72d66ef63,0x4a66872e5098d2315a,0xd0f29d264cd29652a6,0xdf31a4a12687397284,0x6f294523]) (by decide+kernel)
def stopd8_48:=stops 40 [0x1f8feeaa3f802450ef,0x1de36250bf0b32857b,0xf5ea3fd798fe00234a,0xb077970942fc8dca15,0xfb208fe00a583bca22,0xca1f695e51c17c94e3,0x71fc014587785e942f,0x85f943ef2bd90c7faf,0xf5f23f806c50ef09b2,0xd450bf2792857d7d8f,0x3b8014a477944548ef,0x11dc530223bcb44a22,0x888ef2e92888ef2981,0x25111de25a50af12d2,0x3bca7a2bc644a15e32,0x1a0a15fa0a22]
set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 245 2168 [0xe1b90f810f43a50977,0x2b2cb21f47002c0487,0x13595220021fc32a13,0xa69102110004c60e6,0x1220816d68660d8263,0x5488415220cb18d54c,0xad82442885329aa865,0x23ca1ce5221c221876,0x65426548850d704884,0x228d55b0488908882c,0xe44481311161829e62,0xde0bff34700dc222c6,0x69e175b5b91181e484,0xf7c26b488c00370244,0x8f256fef8b9488e0ca,0x57cc6d00684f6e6548,0x890150f7d3fd16c8d,0xeba511264fc8920891,0xdf7655658a1b401a07,0xdf1489001e60d5d28d,0x8ed5b1d483cc1a44a1,0xe70c44880f3869644a,0x4f06ad8244b0dce241,0x856454df5e03801019,0x203802aabff45ae74c,0x44904478bf07a0e7e8,0x71fa62a41e8039f434,0x5f2dca48981d9afc89,0x3eb21acd7e1cd80380,0xe5aa0381cd22d72a6,0x12c89903e]) (by decide+kernel)
def stopd8_49:=stops 40 [0x3bc3144477b42888ef,0x354efec5111de5113c,0xf5fa3f9445c8ef2888,0x3acef282765fd7f8f,0xcd0a1fe503acaf685,0x1fda148877b06850ef,0x43bca662fc61c7fb01,0xd2247f295221dec0a5,0xd5c50bd5c50bf29d1f,0xf1450bf9850af2890b,0x6063f800c50ef14509,0xb8caf281565f5828ff,0x636050ee0051e1de50,0xe3a650af605028cee1,0x50a73050af30c0a1c,0x60502c4e73]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 341 2202 [0x4ceda9845cb01f4777,0x654b43a7c92189065f,0x69d977fdf80700b36e,0x2a6090a5df35d761d1,0xef2ed0aa7f8e2bb3f1,0x652c176d4c22e5aae,0xbd68f55f680e027e0c,0xdc70724226e85b354d,0x318fa58bd228bbc76c,0x16e49e1993dd71a1b7,0xc15550148b195363ba,0xd6914df5ea80960bf6,0x32c22aa01f1eb394dc,0x6adc1254bfd65404b0,0x26e79f5b9a55c5d7f3,0x10c7cfd549d98aa8c4,0xc9c730a6fbfac130a3,0x337a1b48568f448dd8,0xcbd9b949f533747d85,0xe7484c5ee5a4ca90bd,0x909b301d830a6fbd9b,0x5e83d618832a791b96,0xb303d814a5139fb236,0xa2f55a37110b7f6b49,0xd016f2fab155a3ddbc,0x19b632601b89136400,0xeec122a9a0907b437c,0xd5a83fdf822e9603b1,0x995296609a52cc6843,0x831862519828269524,0x3ecfbd69ead24b707b,0x539e89f29fe9341ef0,0x956b9425d81ce12d35,0x92a9329c80ee454ead,0x4b99a82601d8765]) (by decide+kernel)
def stopd8_50:=stops 40 [0x71fca08995e10650af,0xa5f9412b2fac247fb0,0xbfb0d1fec2c7f289c,0x40e32bcd2ca15e2725,0x28102779368028771,0xd40028778028102770,0xa1de00a2a3bd4142b,0x2918af005231de1de0,0x245ef42857f40050ef,0x5f804e72bec3c7f4e7,0x23fd8989297e24b622,0x7a6623f89299897ec2,0x5785f892ac2f490929,0xbc497917fd8494bf12,0xfc5a17ec9a3f801252,0x162a3f9f8d42fc]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 191 2241 [0x6ab8c6296ed5b04d,0x7c434396c9810803e,0x39a1940731126501cc,0x372c1320487da6131a,0xa4f485d41213055d40,0xce4900fa06d9c90811,0x23aa2fd741f202a8b0,0x8a756b62ab439e007d,0xc18a03e80248afa2db,0x606620ce4cb0ab6907,0xdddab63408308d7010,0x7347c201b804180f98,0x673acdd500dc07d033,0x1b4ddeeb5cbe9eb2ab,0x120aeed6dd538fe9ff,0x2419fbbdc4dcd3930,0x46d396ce172db9a726,0xc9c0470ac4314e536c,0xde5383eae6ddad5d49,0xe9e65b17e5ebc944e2,0x274]) (by decide+kernel)
def stopd8_51:=stops 40 [0x71fc03ab95e00fc4af,0x257b278fe9d2d0bfb1,0x3f5617e483f4bf009d,0x48f0fda45fb60fd2fc,0x70a5dc5f3288fe003f,0xa53bc296f17ee8294b,0xee0294be6531fc0120,0xf800a5587785e85297,0x14a7784d85297ecaa3,0xbf505297f6323f806c,0x84c7fb1b1fc0052d23,0xf1fc2ac294beb1d1fd,0xa50813b82944acbeb1,0xa55477a80014a77800,0x14a77800a58c77800,0x1004ecfe802aa5ff40,0x42c84bf2]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 127 2254 [0x45bf8bda65c570612,0x3193994eceb9ce7397,0x2f8cb6ce423138ac62,0x49104993d4a52294cd,0x62512093a938910492,0x922099552e8caa844,0x2ff44cafc4f2422312,0xbe25a845bfc4625f12,0xd5daa72beb9df108f8,0xf4f7e8b8d4094e6429,0x821042edbd12080fa1,0x373e204199e8a0480,0x100a0127b93fbdbf44,0x19a]) (by decide+kernel)
def stopd8_52:=stops 40 [0x7e405ecbf21005ecff,0x13e5f90b232fc79c81,0xf210071be405acbf20,0xc52fe00cd97e68b00b,0xfc910807f96805fc02,0x48ff6c4201fe4202c3,0x64a5f90cc2aa7f1081,0xfec9c817e8ea40bf21,0x640bf20e525f90b292,0x19b2fc50c80aa9bf65,0x378c48fe58554bf155,0xb618b2fc62d617e312,0x217ec062cbf18b445f,0x2c68a5f9046b2fc62e,0x3445f961b22fd9647f,0xe37a1b8fe586f0bb2c,0x86]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 186 1811 [0x5c88f20044088f10b3,0x148cc19013cdae7d7,0xf80068ef07444f576,0xee80de597e7f01ac20,0x211de3affcf323f857,0x602219809a2792791e,0xa7ff679c8f21323cc5,0xe1d4c8f42d0b700a7b,0x8f73323d823d4cc2d,0xc2e135cd3cc2e002df,0xa04f940220e23e0c,0x3107fce73acfa911f2,0xf3854647d847d16560,0x14023e076613fe69,0x9985c7f23e4013423f,0xfe966c075024e9647e,0x3a81276b01d416eba3,0xd3747c8ff08fe0da60,0x12b1ae3e480848006,0xd3ff72404ce4800481,0x824820481810e116ae,0x54ed980e6120a00ce1,0xc304cef648301f6707,0xe1b04c483012420241,0xe0f0]) (by decide+kernel)
def stopd8_53:=stops 40 [0x2fccb4817ecae40bf,0xeecb47f2c3365fb9a9,0x83a397f65e3f8648b2,0xf902c1027f162c52fc,0xff1c9205f8e4902c7,0x2c2227f90e05f902dc,0xbe23640bf202225f90,0xff2440b1fe40b04c9,0xb523fdb102c7f902cb,0xb02058ef205911de40,0x6e4bf6151fc8168877,0xfb61b92fc6e5617e48,0xbe9fecb648bf1b9a45,0x217d2fc80be97e4880,0x17e3264881fc2fa3f9,0xb21b8be244371fc437,0x1220b0f]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 222 2291 [0x8fc130140242401102,0xcc3dcff984c6fbe7dc,0xc2d8ae3121612142b,0xcfbc73121a6a2b89,0x799b8c487198b8e601,0x920092122000a46648,0x4109113301d43f900,0xfea9fb2bcc04100750,0x8fd001a13010401d48,0x3a8ebd121c0b242874,0x4046048a0489848900,0xb00780feeb5666bb1,0x669fa80806b4f75689,0x624442440243c7008c,0xc2458379b8db6648a8,0x8c8ecc9183301bc245,0x8fc72468ccd9a03584,0xff736a0358ecf501ac,0x2001a13c91b006b335,0x22666ea52fdd21e891,0x10024742470353cd9,0x8fe9ff1b4dd1c91433,0x2480247c2478d6e9d3,0x862490248c24882484,0xc01404e49300280492,0x8494849412a7cf3249,0xcaac0ac0d0e6eec484,0x92b092a0050005035,0x1404e057099bac050,0x125c00a0125a12583b,0x6d5a6402812a7b00a0,0x5bb247c34a3a2458d6,0x940502]) (by decide+kernel)
def stopd8_54:=stops 40 [0x205bba205fba2440f7,0x24402e4f7209d65fba,0xe37c813397e7e640bf,0x1a4881f642f13e4885,0xf9220f0fb0c4881f61,0x59902bc2cc817f6623,0x583ec8dc817f6663f8,0x7cac3fd255617e416,0x7f201f25f87cac2fc8,0xc2c3f832c82c3f83e4,0x817e41c17c41c17e41,0x207da5f904ed2fc6f4,0x7ed881009fe5da40bf,0x4023fb62012fc81009,0x47b900f32fdb59a97e,0x24817e19b103ddb10a,13]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 168 2342 [0x5e00ac125812544a59,0x3649312606b1faeb92,0x149266126412626bad,0xa06af16839f2226ad1,0xe126c00ac126a12681,0x5a100ac127000ac126,0x812764a49d19927212,0x724accd3c39927a127,0x76cc939092f1d925c2,0x3578b41d01113568da,0x24fc977eec93e35cb0,0x40093e026084ae042e,0xa109c0440941004409,0xed59b7669f301104e4,0x882b0d48f12811102,0x380881280008812840,0x880224021e1bac0441,0xc9202212d93822400,0x689a5441364e93608a,0xc94509440943350110,0x7309290128e272518c,0x34073d63f9cdae7a8,0xce2cd02d7854af7fa8,0xb5d494a0daf3929267,0x6094c35252c0158f06,5]) (by decide+kernel)
def stopd8_55:=stops 40 [0x92fc81f797e5de40bf,0xfc810397eeb23f9075,0x240bf207ea5f905902,0xbfd4409fd44291be4f,0x3552fc811797e42cdc,0xfb22088ef4ef205f90,0x21dec19103bc332207,0x575117f67288bf6442,0x111fe2ba3f9015d2fc,0x7e25a40bf2180bf218,0x578fe188223fc64481,0x485fae205eae205fa,0xc2057cc205f90485e9,0x5597d6763f8a204fc,0x7f20eb65f902e32fc8,0x1d6c]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 222 2381 [0x3ffd73e7d43a96614f,0xfa79c6b1d439989da9,0x6a2c3a11524f5af3b8,0xc0e71c4652cc555f35,0x9671c232f33f94b012,0xc661c1c9039b893c93,0x70e6564f0e65f65007,0xafd59fd7f1957db418,0x952fe7e49f9867ebf0,0x99ffc3f1769fafcff1,0x5524d7dd4bf5602405,0x4f17e031049ea9d46,0x3f5b27021801886fcc,0x2185fccaed28b7afd,0x552050859aa7524d2b,0x20349fa95901a82977,0x2054bfcd5872767171,0x5d33661b2600d05f95,0x5580346602b0b13eee,0x72ad264028ba61134c,0x7dd05a4e9ca5484b46,0x66097096c0244ccc1d,0x24c82d5ada4b84b816,0xed04a097477b0d3cce,0x9d336b4e62cc202f85,0x338]) (by decide+kernel)
def stopd8_56:=stops 40 [0xfc4028cbf1636040fe,0x2fc805197cc080519,0x86040f72046a5f8e99,0x1627b98205b98205f9,0x55e40bf2a7205fb020,0xa5f9e3d22f4f1c917a,0x2e3fa1889397e24f67,0x97a75e3f8939d797ec,0x27585e893ac2fc9093,0x2f5b09397ad849cbf1,0x4ef0bf127445f893d2,0x3f893c42fd809397e2,0x9fba22fcfdd917f67e,0xb431fed047f3f7785d,0x4d657935a22bed147f,0x5a38fe4d710af60]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 214 2410 [0x3a22d94c0338403381,0xd939806732ec39da6c,0xf5a701f0d293612f19,0xc84d514b8b3019c96e,0x7d69faca2710e66358,0x84be66464f426825ab,0x24442e835139d75a75,0xdd49142b70ac3a3350,0x805f005f0aa26529e7,0x7e9eb29589ddb2d109,0xc04b031cd327bfeb5c,0x2592c06c0c2e4cadf,0xa800d8047ee80d85a,0x30406c3be02a09bb68,0x6c022e4baef80a847,0x601ec24e5b00a84b94,0x7e9fd75016c96c9c63,0xd4ac1b639b39b3eb5c,0xe3eb9f360f7327011c,0xd0873406325b6a2c3d,0x2c64e38b2c21d3a794,0x803400e018d0f7c052,0x2680e04a2dd93abbe9,0x96c1d63806e14b358,20]) (by decide+kernel)
def stopd8_57:=stops 40 [0x91fdd08796e21fb8be,0xa3fda58fee043cbeb4,0x90879dec843d11df69,0x1dd117ec843e21dec1,0xb10f2fad3c7f4771fd,0xb710f0a32fad447f0a,0xb92ddd0c996e6043c,0xd274917e32778bf193,0xe2ddd6e2dc00c9923b,0x4692dc7ddedc5f85ce,0xf4bfb531fc012dc778,0xbf09ddc5fdaa8ffb85,0xbf45b8bf65b8bff1b8,0xbf11b8bfa9b8bf69b8,0xb7dd38af01b8af01b8,0x7560]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 199 2421 [0x4bb8996b280a01a9a7,0x49c04425b2a9c0560c,0xc39a79ea6cfa80884a,0xe1ccdef983992f8593,0x2e7f24d00c400d81bb,0x625e0d406215ca0360,0x19c349791380ce074e,0x5f097b0df12f46a60,0x55875a4c4993d497c0,0x400eb835325f825f49,0x260025fc0ebc96901,0x1400ec425fc25f4014,0xc99530ec0260025f80,0x94a73526bb26049499,0x6484ca9c050098225c,0x130207644a4c202930,0x972993930600a01304,0xa7014002bc96c12614,0x863577eed80a02b94d,0x262031b2a64c381d89,0x2624b0a6ec5d33f685,0x4d5efe5f13163b2628,0xfca49283293187b776,0x580db2f80630d2528,0xd359b147802c801400,0x13184b94050098e098,0xa04aacd9a0280180a0,0x1a816600]) (by decide+kernel)
def stopd8_58:=stops 40 [0xbb004ac1da17360b7,0x3a4961f237a48bbb0f,0x7ee82e4b7004961d61,0xbc1eae827491eaeaf1,0xd867448f35c48bd744,0x6922fdd08247b86245,0x3cdd5e2dc03a247788,0x91eee97123d5d04692,0x87c7f00e891cee8434,0xf05abaf05bba09d2dc,0x6ee9a17eb87d5c3fba,0xf10d1fdd082ddd0ad9,0x33296ee887cb700e8a,0xc5aba5c5bba08d2ddd,0x85bba445bba645bba5,0x3a6]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 234 937 [0x761c7db764eb6abb8f,0xee3c5f3b2640263c8f,0x3c03a3ceec4c904c88,0x4f499423c99323b6ee,0x1feaa5e37762658265,0x265cdfab00e8015877,0x588ff3b266000588f,0x1f29332132a5b263c0,0x404cc84cc04cb04c81,0x9a092f2501588f4e49,0xefd2674d499c099b09,0x58764cf04cd19f8fb6,0x4ca84cb9bf266c8f01,0xca1d984c084bf04cf8,0x132c133c133800ac47,0x9a02b92607ada933e,0xc2688d458f3174c9a1,0x2698f4326942690268,0x7ad6e3fdf5bd1f1eb1,0x1e2eb1fbf2e9c78074,0xfc4d004d39ac787f7f,0xc9a93d9f0c9a825a6a,0xac26a824c0cfd1faef,0x479ab93580b0ff5b26,0xd1e2eb164d68e2684f,0xa4d602c202b04d492f,0x35c5724c83063d289e,0x726c426c0f27a935e1,0xa062e9864d99a93645,0x24d43174fc4da11e49,0x4db06f8c9936a7858f,0x9864db85f7e990f60a,0]) (by decide+kernel)
def stopd8_59:=stops 40 [0x8696ee8354b77550b7,0xe29c03a29c03a2ddd0,0xba1dcd347f48f1fdd4,0xb93cc027595e9223f,0x2417279de0b92dc312,0x42e4b700482e4e708d,0x931fcf0c773c11fc23,0xce579868fe00fccaf4,0x3bbae8fe0099caf644,0x2578cf0c4af1f6542,0x8ff7999cbfbc2fa5f8,0x2fed647fbccd25fdab,0x2fc35e2fda5e27ef52,0x1fc05e23c05e27ef44,0x16648af19d]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 189 2488 [0x3d91c90d5aeff514b5,0xb5b602b1e4f7eac056,0x78805633f1fe0c89a4,0x3e074c1b54a0d1ab55,0xb19b8fba347d0ae80a,0x802b1e38947d46e202,0x326444d2645518c1d3,0xbc44d117402b1e0158,0x3c9dc78be0880ac0c4,0xa405623f24552726aa,0xd11952a6190c43b421,0x3764751788ba326445,0xe808c631f4a51222e8,0x3a03286108a1ca100,0x8f7602b064d3014094,0xa4ca1da91d32931ee2,0x2014024e9e1168ae4b,0xe5f263ddbb014029a9,0xc8b771f6d301282772,0xe7852af4c054a193b2,0xea06ed18f78cc4231,0xcba876aa5a15e41480,0x14a448b616c47168e5,1]) (by decide+kernel)
def stopd8_60:=stops 40 [0x4ee5d8ce8f648674bb,0xb46747d0011a48eb24,0x25ea78922ec0046923,0x619b123cd9ac7f245b,0x9523bf5122fc9ec917,0xf120c72fc924f97c00,0x18922ed2847f2418e5,0x5e8625e0f314724579,0x84917a4831cbc2418e,0xfc312f07a918922e52,0x34247d919922ec9602,0x490bd3391fc9662fc3,0x45fcc2457861048f72,0xec00624778a244f8a2,0xc48f90c6725d923392,0x312487c865]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 187 2436 [0xb62760271426742b5b,0xb62764149d92d192a8,0xe8b7627680c9da3d8,0xc4ed8ec9db035458f0,0x3b80bcfaffe762fcee,0x21dd89d03c4ee01f69,0x192098625d403a09a,0x4d205c19209dd09a3,0x94b76f13bc2baaa01d,0xc783aa09871500e826,0xdf254f87e93bc47934,0xee3c03a09911dabec9,0x7807413243b56c01d0,0x77d5ca6efda4f007fc,0x2fbf26dc2f936c1310,0x14131238501ec36eef,0xe12c02f01db3937013,0x9e31d93c44b3ffd6c9,0x90149d10de7dbf9dd8,0xe509e423c9d233fe27,0xb13c00a4f311f9dd89,0xf204f191e4e99e279c,0xd9fe4c98ed5b64f284,0xbaa5c9e823ddd89e81,0x584f519f3fdd93d258,0x9ee1593da13d82a4f,0x9ef]) (by decide+kernel)
def stopd8_61:=stops 40 [0xe479861048f32490b9,0x90b29d61a6123ac312,0x861448db0c2891f618,0xac006247d86243766d,0xf0eb0c4a71d6003123,0xbdd7c91776b63f8024,0x922fc909797e009443,0x33c22c917612a3f84a,0x122c779558fe00412,0x78066f2bc0121013bc,0x8695e016fcaf2ab005,0x42e72fc0120e33bc01,0x15e00b9caf005ce5fb,0x8db075d82772ecb9e7,0xf6ba3f8008d5876800,0xe915eec23f85984e95,0x59b42bc2c]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 249 2367 [0x7c0164e184ca052d95,0x3b837eed527c827c42,0xfe4fa11e4f99ec4bd0,0xd4f49f009ea15802c2,0xfd8f27dc27d800e827,0x49eb2d9b6eeec4f88e,0xddd89f93d27e027d4f,0xb11e4f616dd80742ad,0xb71bbb13f413f07a4f,0x63c9fb23fd27d827b4,0xbca01d1293dc5b776f,0x3c99609fc04be03b92,0x9ef3d564e5000b02e,0x4fc04fe84fb92c9f2,0xf1f1ab2c7fa4fd04ff,0xf68f0c03a0bd83bb23,0xa02fc01d01b63fd8f3,0xc3bc37fed3262c764e,0x62b00e80158764d38e,0xb12fc0ef4df93fe13e,0x4c58500850009ad47b,0x93e813c40b0f56bfca,0x91f6280800e80158cf,0x940d02c01d04d404cb,0xa5478980077c572630,0x660280827fc1650189,0xc278c2814281026a42,0x3bb8a060c1a0efc27d,0x4b5c6ebcf941004a07,0x82400dc26f826b4263,0x28280cee4fe04ea812,0x826fc2638d69282c28,0xe491941a7a52830275,0xc507050481e0050204,0xbc6508850805078e0d,0x28140a674de1843c11,0x2e275cf0074142406d,0x4ae6baeb7395542e54,0]) (by decide+kernel)
def stopd8_62:=stops 40 [0x7c7f0b30d12bd3cc7f,0xb73011a5b859bc2bed,0xec57859b02bc2342c4,0x5ba41f42cdd8caf0b3,0x5f3cb1fed846f3c910,0x664ee57803c92bcf2c,0x13b95ecee3fdb18fe1,0x6c42ccaf08d1ed2bc0,0x42bc35c2ccaf1ed1fc,0xcdd54af0016657859c,0x2ced9caf0b3b652bc2,0x91bc7b46f0b31ed2bc,0xbc2cf915e202ccafb6,0x7652bd9e4234af0b31,0x3f807672bd9ec7f1b1,0xd88f695f6d6]
set_option maxHeartbeats 0 in
theorem stopl8_62:stopL8 stopd8_62:=stopg8 (stoph 74 2579 [0xfe7faa111898320cb5,0xc4ff54ac4a84552b11,0x110045c4186512289,0xaa03881575542a80e2,0xe212a10f14543a84ca,0x401c4b0c4ac0388a80,0xd844071152022001c,0x54950880e2388071]) (by decide+kernel)
def stopd8_63:=stops 40 [0xc49fb6f1fc6c6db4af,0xe11a17e5ddb88de206,0x8e3f801011a67db98f,0xc00f695e00234b1de3,0x95e11a38e57dba802b,0xe02ddcaf1c71bc00e3,0xbf38af007be57dbc8d,0x16e4e213a5bdbd8fe7,0xe009c4af67d1fc9c44,0x5b99d8be6763fdbe8d,0xb408fe013d4aff09ea,0xbb22bda0c7f009ee57,0x46e57b438fe94a3f91,0x7fb7f1fc011b95e1ae,0x17063f970b427ee04]
set_option maxHeartbeats 0 in
theorem stopl8_63:stopL8 stopd8_63:=stopg8 (stoph 112 2589 [0x712c51b00e21b201c4,0x288028c71170618c40,0x51101759ca02202884,0xc0710088150944604c,0x440512851185121a,0x19b32a4038851001e3,0x289cb144c07a80e22a,0x7eb38a280a270a2803,0x78a29036d328a414da,0x8b014da65159eb1454,0x128b48f28ac8f28982,0x38a2e1d2fc51505148,0x8284a300a2f0d3145c,0x14a321c61425188030,0x5337b28c8b78251816,0xb40]) (by decide+kernel)
def stopd8_64:=stops 40 [0x6c176e2c17c20b849f,0x402cb0758ded82ec67,0x83cc826c176016583b,0xf5582fc82ec17619b5,0x82ec31ec17c02c523b,0x6f160f3147b05787fd,0x60fb18db05de0b05f8,0xc308b079e6b05f8669,0xeb001ac1f61ac723c,0x9bc2ec3589c75800d6,0x580b0f0eb4f3b05da7,0x8d82dcc582dec3c9c7,0xf80b110efb04525d85,0x45833ec05f976d123,0xaf0170a579dd8fe0,0x4a52bc05c395e776]
set_option maxHeartbeats 0 in
theorem stopl8_64:stopL8 stopd8_64:=stopg8 (stoph 49 2521 [0xd93bc6b9145b0b6b5b,0x7980a60a3ca330a332,0x23fddb8ca353d94684,0x328d0f7aaa6fdf4a35,0x5668a350a360a2723c,0x51c851c05170e28dc,0x146c146478251d]) (by decide+kernel)
def stopd8_65:=stops 40 [0xf00b01c677802d60ef,0xc2bc2f432cbf0cb705,0x196b0ef33f585f99ea,0x530cb2f86f432cbe00,0x599eac3b82f432cbe3,0x96b0fc0cb33f587f06,0x6597c0032d61dc13a1,0xd032cbe0cba45f04e8,0xbe0cb885f06b86597c,0xcb2f832f917c2032c,0x7e19738ae001965700,0x5c17c01c2c3bc2f5c1,0xe0bd705f1a9b82f86f,0xe09d70b0fc701f2b0f,0x7c97e9523f8070b0e,0xc17e13ae0bf3671fdc,0xc15e01c17e21c17ed1,1]
set_option maxHeartbeats 0 in
theorem stopl8_65:stopL8 stopd8_65:=stopg8 (stoph 148 2616 [0x4762a7b54b64fecc12,0x207b5078e147a14781,0xa51d89ec51f851f002,0x28f016520051f06dd9,0x1028f4290028fc0110,0x8abb2900016c0f2001,0xd86948414821ed41e3,0xed4521852086ddaa51,0x8147a1486148414781,0x76d5da94860790008,0xaae54a4435b9571488,0x9005b0d28f49404435,0xa2914940441daaec3c,0x79238a3d2d9ed49cf8,0x11125043c0948c4aa8,0x4425b2a9c04401170,0x450043c36e043cf65c,0x2ba292017e291c7760,0x4a9b3a78683294925a,0x252512f8d36e044c5,0x8ac521011801130044,0x52591554fb41a982bf,0x20524800b052685260,2]) (by decide+kernel)
def stopd8_66:=stops 40 [0x5c17ce2e24be7138af,0xe717165f383772f8dc,0xf92f9c25497ce129cb,0xc13ae0be706ce5f380,0xc19c17cd1c17ce2917,0x705f380d52f9c0ad97,0x8be10e0be7110be0d7,0x8ae00e0ae00e0be71c,0x3f8de882dee347f713,0x7e2c71fc00de95e92e,0xfe013b4af6911fcb1c,0xa3f9de8ee5923f1648,0xaf7691fc01f695e90,0xe1eb1fc017695e5db1,0x7ac7]
set_option maxHeartbeats 0 in
theorem stopl8_66:stopL8 stopd8_66:=stopg8 (stoph 171 1958 [0x702bbb6193b9404415,0x33e3f285d576527852,0x4a62a9ca520a510a50,0x4ac4aa94aa14a84aa9,0x414b2022814b014ae1,0x14b83b296cb14b4120,0xd022e14bc14ba14a8,0x949761380884a1a912,0x177760450772970110,0x80ca610a6033ea94be,0xb3b29900110298c298,0xcc58a510a6513bb965,0x4a83b299c765300194,0x2d02302a52b852a869,0x14a4149e06a644f54,0x4ce14c8008814d214d,0x602f1eb6b280882aa9,0xfe4a1853585350ec35,0x536053507ff8a6c1d9,0x19529b42514251032a,0x4714e0128814de14dc,0x251895529c029bc29b,0x9cc29c895529c4251c,0x8c14e81290110c1952,0x30a711c53a81910e12,0x65542129d48ca740a7,0x2212aa02212aaa8]) (by decide+kernel)
def stopd8_67:=stops 40 [0x44bfb8f1fc2f43e4bf,0xa182f4bfb931fc2f6e,0x585eac2d92f5d85617,0xde161ea18eb0bc0c7,0x58578610b0f75cb0bd,0x58778a584f8a585fcc,0x76b04bcbf5c31fc006,0xca8fe0042c33c22d61,0x95e72a00af0172a579,0x165877807692bc022c,0xb64f12dc0080ac3bc0,0xee6163ba298fed3237,0x7784d87997ed840799,0x90097f72e3f806c1e6,0x2dda07997f7323f879,0xf3e45b880f3]
set_option maxHeartbeats 0 in
theorem stopl8_67:stopL8 stopd8_67:=stopg8 (stoph 154 2678 [0x8044005b004415a74f,0x5f6ecbdbcc79049ba4,0x26c538977628f3fe3d,0x9b14e25dd8a3ce248e,0x776208a47d8f389248,0x31e7524b1b7291b389,0x9fee921e505138a456,0x7f9b4d83cc1ca5d25d,0x1e685d31e692e12f52,0x5973883ce1227fce54,0x83d032e20f3c0904c6,0xd18be4bf4b8255e184,0x2affb6d5b5a27c9274,0xd768602152e0a701a7,0x232b9c223123672d63,0xae78fe7367d6b9b7e1,0x393bd7a86041597c3f,0x1ac7f]) (by decide+kernel)
def stopd8_68:=stops 40 [0xe2bc007995e003ccbf,0xd92b4bf6c95657879c,0x84d96797ed841679ee,0xb76c4f65b806c59e77,0xb65c5b806d48e76da8,0x4d89714d8b70c1365b,0xb76c7ca5b800cd8e71,0x5f73a3f9c28fedae6c,0xdee847fb9f1fc01a49,0x9ccaf273e45b882732,0xafba31fc9ce715e00,0xdb08ec6bdd28fe5dec,0xd996f74e3f84df627,0xb708b6c59845b62ddb,0xdac7f00d8418ed9a6c,0x2ef2bd]
set_option maxHeartbeats 0 in
theorem stopl8_68:stopL8 stopd8_68:=stopg8 (stoph 134 1541 [0x801a035f5c7f397c26,0x800d0549039984af39,0xa94152a4c31b3aa548,0x70a960a9333c7ca950,0x95306a54b054a19ca9,0x4999ca990a970a9533,0xc54d04a5054c854c05,0x3607e28f289814a9a1,0xe2a742a708dd929615,0x11ca54f854f1ac675,0x788aa33c5510550855,0xacaddd953a153600ac,0x15486a55204a600bb9,0x62a942a940ddc780ac,0x4dbfb556dc7e77e306,0xaa70aa62334675e8f5,0x72d465455405510dc,0xd1522151c4639a0308,0x50a85550554854c0af,0x425560555855405528,0xa8]) (by decide+kernel)
def stopd8_69:=stops 40 [0xfbcaf4871fda747f,0x84d90097e01b04d99e,0x563f84db4f97f7523f,0x3f8009b23c004d93f7,0xbc0362c77a5a8ff75a,0x578076b2bc0361013,0x5d795e012d4af4b30,0x2072beecc7fbb11fc,0x8fe4f7e0b72079c578,0x2bc013d95f76e3fdda,0x57ddc8fe70e3f93dce,0xaf4991feeec7f00416,0xcb02bc9e5915e00fd4,0xd1fc013c95e8f23f93,0x1aa919f489bcbfbb]
set_option maxHeartbeats 0 in
theorem stopl8_69:stopL8 stopd8_69:=stopg8 (stoph 123 2381 [0xab854c3a08955a1195,0x990a8f025570e2ab42,0x5819f3955e2bd738ca,0x30a825590558854b85,0xc5679429181eb1eca9,0x56815661562155e470,0x2e2ad4ce655b95361,0xaa48f952418ab70ab6,0x55c801b8559812ae02,0x54255a05551d1255d0,0xaf07372aac2aec2ae0,0x50955c157a15583952,0x818525d43766d7ed7,0x455f9a9932af8d4abe,0x8a1315803825601e76,0xf18256086087f0aedb,0x68ca9a3dae73261]) (by decide+kernel)
def stopd8_70:=stops 40 [0xf1ff513797e937a8bf,0x97e96fa8bfd4d09f26,0xea0f72ff5302ff5351,0xe03513f77e3feaec4f,0x522fcc2e916e03511,0x6148efbc11ff3522ff,0xff7863f800f7a47780,0xbc05e395e77e3fde28,0x1e4af01792579df802,0x20348ef005a91de01,0x2af48ef0010748ef0,0xbcd0c72f831ef2cbe0,0x90c7bd12f831ef3cbe,0xc1fe599c48fe46290b,0xff3892ed71c3fcbb0,0xbbc16e19a9cb7]
set_option maxHeartbeats 0 in
theorem stopl8_70:stopL8 stopd8_70:=stopg8 (stoph 185 2384 [0xdf7e752b0c2b08cfe2,0xa0b0f7eaee3f9cac41,0x158c470e55a99b3958,0x9fd57ff3b2b20f158e,0x8717e7656482d7fb7,0x633feb6ecacb252b28,0x77a126351f146304ac,0x829201eb9e2b2c2b28,0x6191b6150dd67b42a1,0x84ee05668566056205,0x6705648564054d0519,0xfce68e5f3176e56785,0xc0fe2b280fad0dd8b1,0xb8ad00c5ad452b2,0x15a679c5690568862b,0x2cd84ad41d0d537b77,0x9598006e15a2783dfd,0xadee92b542b34f1bce,0x9d19f2b3c0fe2b380f,0x56b0af695e4d7bb462,0x73fecadbdd3354dd2a,0x5db87287b01a0c98aa,0xda232b649656c056b8,0xb62bd9d79151c3d90a,0xf8bb72b70b61ed1295,9]) (by decide+kernel)
def stopd8_71:=stops 40 [0xf07aaef05a865de0f5,0xc2bc1ae1a67839c324,0x297e5fac8bf15e0970,0x5ec08bcaf6611fd904,0x3645f8022f2bc8be21,0xdd91e097ecaf54bfbd,0x3b695f7ae3f9e1b22,0xfbd91fcb2c7e2cb1fc,0xed563fb548fe00d54a,0x6457b212d2bc027795,0xcaf9088afd0c8af191,0x57c8545ea658fec83a,0xf6120af0d20bf901d6,0xb014d2bc5dc7f9110a,0x5348f14d8857]
set_option maxHeartbeats 0 in
theorem stopl8_71:stopL8 stopd8_71:=stopg8 (stoph 169 2775 [0xcade003a0add3de95b,0xadc0a3e5fb2e9fa3e3,0xc015ba78ad95be47f8,0x15c015be15bc78ad95,0xf49f55ec3db3d1807e,0x1f01315c4007e15c25,0xf560841d233097a60,0xe10e6aa1304ae3050b,0xe200e2183284bc39ef,0xaa95c830b4c354aa80,0xae41cc3515cc15ca4,0x4a2b9c2fb094654ae6,0x61c5740dcae70ae818,0x2e541e805079c141e,0x1e01c90364ec984065,0x2575098456ff4ae906,0x4de18caec0aeb03614,0x70afa2fbec5768af41,0xfa187c00f896025857,0x82aa02585fe8be7ab9,0x57882aa57785780577,0xf3b431111aa295e02a,0x52bc8543e]) (by decide+kernel)
def stopd8_72:=stops 40 [0x25c5e9668fec83c4bf,0xa644f8a645fcc6457b,0x3fb20ab2fc00664778,0x8d8323bd917195f7b6,0x4d8323b58320a33bc5,0x6183239d8322353b47,0x589ce61914e61915e,0xb21132bc20d915ec19,0xbdf1fef747f642565f,0x43bcd2d915ec84e4bd,0x6476b20e32bd906ac,0x5e0192a3b54322b540,0xf416897fd1915eca31,0x88ef6ad445fa26452f,0xb7017e5d380bf005a2,0x68c05f8c8e02fc4]
set_option maxHeartbeats 0 in
theorem stopl8_72:stopL8 stopd8_72:=stopg8 (stoph 221 2793 [0x37a12bccf66cb31426,0xe817cc951bd4c50fb3,0xd80f9be62fa12bd000,0x459bf48257a91f301,0xdc3662d81eb3df15ec,0x2be43657c001f9e2b,0xa6c2dfe2bcc188c07b,0x84534af602dc595e87,0xb5a1080ec5b541ed25,0xfc05315f604395f407,0xf035ead95f615f404a,0xafd093db8a0f7012b,0x4980f748883de04afe,0x160078aff3ada18901,0xe21160416022df4c9d,0x16cb050b040b032d95,0x2a5830a8a13628203b,0xf892c229a1e607c0f,0x96102763271f8c5838,0x228552c20f6286c60,0x6d0c4c2a0f90154094,0xf225855022802502fd,0xb21fd7edc1f401f30a,0x7e5ea3439614161209,0xe7fdbc25848acff9f,0x658586ef809e182585,0x972ad96181bdf0798b,0x6225ba303ce009e5b,0xaa5da2c3407a01fafc,0xb0e1596]) (by decide+kernel)
def stopd8_73:=stops 40 [0x8bfc10911de57688bf,0x1abcbf018111de26e8,0x5fe02b92fcaef017f8,0x25d97f7c380bfc08f6,0x7fc026e5fe015d2ff0,0x2fc3602fda602fc4dc,0xfe00d52ffb602ff03c,0x2e9785d80c057e0e45,0x44e5f802e92bef8c7f,0x4b4bb6471fc89c7f44,0xc7fbe51fc009695e18,0x19e1823f801912bcc3,0xdf38ffa0574bf01a11,0xda0bfd120afd0d665f,0xc447f01a08f0]
set_option maxHeartbeats 0 in
theorem stopl8_73:stopL8 stopd8_73:=stopg8 (stoph 274 2827 [0x547f6f7c219e2bbe46,0xccb0d17e03113f2c3c,0xfc8d304b0e006217e1,0x9153f316205b296204,0x69fcfcb110cadbeff,0x7cc58a858a05898589,0x6fc7a34b1327e2aa6f,0xf2c58147e5cd68fcbf,0x8fe7e58c058b802785,0x2b013c35ad9500c437,0x500c436559962e1628,0x915dad5f80c45f55e3,0xbb4fed950090793cb1,0xd677e578b5e550c4e2,0x5b33ad5658d00310d9,0x6d8d1638379636009e,0xf1ed52c7418a02c685,0x59080310590058f858,0xca6e7e31485911dff6,0xff98b96482a62c8cef,0x258c1e1658a86dbd7e,0x895e4d0c562bb40620,0x82c94be6afbad2285f,0xc50a1131a5f2c842c9,0x5b5f40fa8d854a64f3,0xadb773bd3b6c28b271,0x964e1652165000747a,0x8d7500e82ca4f56352,0x62cac77e6baa76a2ca,0xcb0b37aae2cacac2bc,0xe86321580c42a5d7f2,0x88a0310a975ffc2af0,0x623329d687ebf2c382,0xa44b2e0ff99fcb2d00,0x683654aba76a2cbc5f,0x659893a52fcb96600c,0x82cd42cd02ccc2cc81,0x8d82cbc2cb4149c0f7,0xe166c06f9ad16bc2a1,0xd0b62c6c2e59a91966,0x59c05991e335d539]) (by decide+kernel)
def stopd8_74:=stops 40 [0x1115eb9117a1e288bf,0x911de29113e29117f3,0x3f855a22fefa47f001,0xbd6491fd109597f7d6,0x223b5104095e27288,0xbf008951da89515ea0,0x16b2fc79da17e8aad0,0x7e46700bf76f805f34,0x1d65f9f0c02fe00c69,0x7d22765f066900ff80,0xed0bf0c2765fdf68fe,0x7b43b12fefc5a17f7d,0xd2fcfa43acbf687625,0x542d0b72a1685fb475,0xaf697e65f919a7c976,0x8cde17679ed0]
set_option maxHeartbeats 0 in
theorem stopl8_74:stopL8 stopd8_74:=stopg8 (stoph 186 2843 [0x727bf73096601b2317,0xfa2cc4362963a18b96,0x658f06096742b6eea7,0xd17996661bf372ca0b,0x59a1e96646658f8116,0x17f1678045ab2cec8e,0xc1b314b3d0ddb2c803,0x590859f801f93f5167,0x6370b350b383c5948,0xf00b72ce8afa9bcb39,0x5366cfb45911ecd2c,0x213dd072d009f28b23,0x940b2517e19ea8c59,0x164c168200ca04b360,0x9dad14ba65a109966e,0x71fcb4413ba5a189ba,0xaed8fdd3d309140910,0x2f10b4513b61780116,0x25a18e01acee2c6390,0x2d242d202d1c2d180c,0xd385863a7a61b5c5d3,0x7f54e6dc9ee863a7e7,0x65d308b5769ffbeb72,0x865a505f7e9c7efcba,0xb441c5a505a589]) (by decide+kernel)
def stopd8_75:=stops 40 [0x353ecbb3cf1bcf3c7f,0xbe6834e5fb4bf52f86,0x7634e3f0d38fed069c,0xee23fb47712fc30c69,0xbfbf70eb2fda0f997e,0x83acbf1f31fc7cc3ac,0xc3340b73fda07897e1,0x13a97e16e3f860b72f,0xc5e8668b8fd2751fc3,0xbda242f4334487eb45,0x31a15f31a17e1a6343,0x7da27e97e19a0b29df,0x5597e29a13e185343,0xa32fefec7fbf91fda,0x8685fdff8ff7fa3fb4,1]
set_option maxHeartbeats 0 in
theorem stopl8_75:stopL8 stopd8_75:=stopg8 (stoph 202 2891 [0x881b704883880712c6,0x4ae4e9c24513848a04,0x36ec02212904540088,0xe13fb7bad367d63f9f,0x580d659bd7e7f08fd7,0xa6831d0aed01883ff8,0x80c411ff39a163a703,0x412abe9bc863c08508,0x6774cb9728fb527ba6,0x7595938fce53f6d80d,0xed973ff398f143e8fb,0x3edd661364cb229c63,0x68cdc63c5d8fa492ee,0xc522f11791efedb09,0x24d84b67797e86daf9,0x1d8d7ebe5e86ddbacd,0x37ed47a39db2afa64b,0x126c25c33189c522d1,0xe71f95974dbd61f007,0xa7c66c927df692f6e8,0x2f05d3b4354825d13c,0x97f529b72e9e6b1ac1,0x55f]) (by decide+kernel)
def stopd8_76:=stops 40 [0xea15f53004bf30d0b7,0xf1fdcc5f9fce62fd86,0x17e3539aa1fe7c798b,0xa9cc5fe66b52fc6a6a,0x2ff31da97f98f4cbf1,0x861cbfcd80a5fe01e6,0x98bf15f1ff30af97f9,0xdcbf6198bfccf0bf0d,0xfcfe5e1779a217f983,0xe5ea16f50714bfc071,0x61fd2ece5c771c51fc,0xc42bd811695f8123f8,0x2f43c6a17f8163f916,0x1fc55427e6542bd754,0x6078fe15750bfc0d]
set_option maxHeartbeats 0 in
theorem stopl8_76:stopL8 stopd8_76:=stopg8 (stoph 223 607 [0x57605b5045205d3f52,0xd57277f28b6b0b633c,0x6f31d40727f54e6c31,0x4b6c0dbbbf5aae4f96,0xdbce5b785b705b68e1,0xdc4716d816e00ea277,0xbf396e45b2db82db42,0xb750b740b733bcb733,0x1de5bb85bb0ab87550,0x3bc555c5bd05bc85bc,0x17dcf6c75607520b79,0x3e025ba0ad736ae7ef,0x542b9754b7b075706,0x3dfe8b2de82dd4af54,0xa53d1d6018fc015054,0xdf5ea80a80bf6c1548,0xfd50fa3ac83a983200,0xb7c3bed80a80b962a,0x52dfc1904f4b7e0b7d,0x420b821d9cb810b801,0x83825bd9de1cb8306,0xf9cb8608a62d970a17,0x2714da73114e06bdb2,0x8128a5b79a96dc16da,0xd6c0560c1f08132002,0xea5c391eac6ec0563,0x62df02e28552e20545,0xfe1b2fe96f817f478b,0xaf8a5c006cbc7a6296,0xb572c5c396cb810d97,0x62e08d4b892314]) (by decide+kernel)
def stopd8_77:=stops 40 [0x88fe62a16f5028cbf,0x151fc33b996f8263fe,0xe45b880f12df05c77c,0xc007895e003c4bf0f1,0x85c7bae485e878ce2b,0x5fae1652be62e2bc30,0xf5c3764f8a5c4f8a5c,0x99b8fe7aa3f800cb8e,0xe01715e01717eeea3f,0x71ea19705b9faba715,0xab8594ad98b8ad0c21,0x70dd93a29713a29717,0x2f5708e97a0032e3b5,0x8cdcbd5c59a5eae3d5,0x2e7752f5705b97ab]
set_option maxHeartbeats 0 in
theorem stopl8_77:stopL8 stopd8_77:=stopg8 (stoph 295 2948 [0x517107852d736143a7,0x72edaa62e732b2a76f,0xe4ed07bfa32e28f71c,0x3e33dcd4f893a2e2c2,0xc785c705c685c6018c,0x805ed187c87bc5c505,0x6ad927ca97227b1e5c,0x488ff178f2e4c2e481,0xdb14fbeb172847db2e,0xec5cb1e2e545292a68,0xe9f63fca1201d0c125,0xf58b970b9513a4ddb5,0x414d97301514bd3197,0x2e6857ef63fd68f2e6,0xb2e702e6c2e4cf478b,0xb970b9d0b953b97280,0xc12e7c2e78f6c9fa3c,0x365f32e84162f8ba00,0x2af530db1e98b62e88,0x73e7a6c3e33bcc4f89,0x2b0e9547898407ec1,0x5d205d18ad0aa362c2,0x1f21ec7fbc5d305d28,0x1927d5a92e9cb61fb8,0x5e3e3cb980ba90ba8,0x62eac8f2ea8f1fe5c9,0x3c5d6029b2ea02a6bd,0xfd6cd9752007458bad,0xbd62eb82eb02e60f63,0xcbaf3d1e29b2e602a2,0x97601fe5c99e8ff5a3,0x5d985d585d905d89e,0xf1e5d705da85da05d6,0xedc2ed88ff028a2762,0x54cbb90bb83bfb2f62,0x8968dea65dd85dd06c,0x7a18b97780a01d1eef,0x1255b745df00520297,0x29776eb2f00b265df9,0xa5e106cb8a5e091fe7,0x11e98]) (by decide+kernel)
def stopd8_78:=stops 40 [0xb8bdecb8bd60b8bd,0xc98be5d38ad00b8ad,0xaf0c2121ee18814bf,0xc9f14909f1490bf989,0xfc987f001921de906e,0xc8b71090b72051fd30,0x7e864c90fc0090af49,0x42b4308487a8620548,0x4e8a485ea41652b662,0xc90ed483764e8a48,0x90bc4c90bd315485e0,0x17ac1217a40a90bd4c,0x17a93916a21216bd92,0x96e92715a01215a012,0x31a7]
set_option maxHeartbeats 0 in
theorem stopl8_78:stopL8 stopd8_78:=stopg8 (stoph 284 3011 [0xb457641cd80747adbb,0x7de58a6fd8c516c746,0xc72231379f58fa23ea,0xfef673984694aa8fcc,0x3e87d666ddb5fa4d31,0x31f1539ce5580979eb,0xc4bd8b3192f7547bc7,0x31228fb4be1491362c,0x7ed244579f0a48fb1f,0xe90d51cc4bd882251b,0x6c491b66c8feaf3e15,0x919897c2a3e62f8d54,0x7eaccfb445eca944e2,0x3d16606acaa5eca966,0xabd87f01fe51789ff4,0xf5460fe43fca2f127e,0xfcd07f42b3fc62d173,0x9cfa59b6980aadd822,0xc1d4f1c94559539cab,0xa8d88ff201782f1664,0x782548a3e589bf611a,0xecd1f4aaa84aae3e01,0xaf425571b10c7c713f,0xc7f9244ff429365d20,0x18fda9846aa30955c6,0x54b3657c7f9c492249,0xa8a952ebfe6a1a22f6,0x672a978aa95b1645ab,0x8c47a2402f1e7755d1,0xff2017808fb8868ff3,0x96bb1a344347188f44,0x44147f945e3b10178d,0xcff555189]) (by decide+kernel)
def stopd8_79:=stops 40 [0xaf0019e1ce18654b7,0xef14c09f14c0bf98c,0x6762bc308ec6b800cc,0x7e59861712dc57627e,0xd3041ce192fcb70c1,0x2bc0061063861420d7,0x23c54c23c54c2bc31c,0x4af0130af383fcc1bb,0xcc192be616695f3122,0xf3837cc3857989853c,0xaf2210c57cc1bd7246,0x1bb23c50b291e28594,0x5c7d3d71fdb0c7d165,0x4fd2bcb4c5f2d31fcf,0x6146780]
set_option maxHeartbeats 0 in
theorem stopl8_79:stopL8 stopd8_79:=stopg8 (stoph 307 3092 [0xeefd5ff5b76118ca3,0xd4d2401f9eb6efc55f,0x62bb8d62ec635f6e1f,0xff0dc3f464703fd237,0x6b3adbc793a9d89b61,0xaaf91c50260a7d9789,0x8ca271f68130525e25,0x3d18324826181ff811,0x8a89aa3aac8d921234,0x2608ae49226a36829e,0x8b8e739cdc50a59261,0x2f4bd19d167371201d,0x22692609a29206898a,0xe6751736ebd5f20144,0x7d5f14d92a15eb046b,0x9314df8826b7d6af8c,0x7cbc29b2f04d68baff,0x5826aff807603c83b5,0x3bdd18537dc2dfdf7d,0xa69416fe0190cc5f4,0x179848db7f21f56f36,0x1af6fd462e2000116d,0x690714d5a4de9dd7ed,0x428b46be429bf104d,0x6bedf54b1441131010,0x585d7e880457fde2ce,0xbc34929455d49155ff,0x6d046bfef100a257c9,0xfcb134f80512d9bf47,0x6b7805100512d9b200,0x26429b4fd624fdb2a5,0x2429b2f58bd5fb6715,0x7a50a28d7c2e38a456,0x8f3e94b4ed4939459d,0x193c92]) (by decide+kernel)
def stopd8_80:=stops 40 [0xf861470cf0c282dcdf,0xf4b11fc505b97e23e3,0x28e15e28e17e28994b,0x289f7771fc515695e,0x2bc9f15388f00288f0,0xf8a0b727c508f93e29,0x3293e292c49fc1b144,0x478a384f8458a26c51,0x29ddc9f1455a478a38,0x1f5de47fc1d1f450be,0x7e003163ff07c6f779,0xc3462ec32a2fc30409,0x10277800c58ef0ad1f,0x63bc0069077800c,0xde8ef001951dea]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl8_80:stopL8 stopd8_80:=stopg8 (stoph 396 3153 [0x131fcd25cd7a7b515b,0x4945d517a5e95ab628,0xa75f5893949534f449,0xa32c35d4508065882a,0xe4f398f36acbf93d1b,0xb3f7242547927620aa,0xa39cdc3a229f57c5f8,0x7fde2af91b147dd246,0x7d3014414fcab8a04d,0xbeed688862331010f5,0x6bcb7d10b5ea8de718,0xc2403f3d45246e34a,0x51bd3541d644c50405,0x528d259ce7351f8b97,0x62ebf440620a7de6f0,0x7835b2d58b8810174c,0x87420599f117cdd3a3,0x1020cd36a32fb4ead7,0xa2b15bf75971030c9b,0xedd17ac1567197892a,0x5e2f4be53e3c8db354,0xe6c5c52ef05663f251,0x1d476c9b152ca3f2ad,0xf440d0803f0626e62f,0xcc03f05f7ad59f5ab3,0xd2a494ba6468de590a,0x4d59131c1038f754d7,0x289ce5aba7aabd0655,0x81e674fb35ff8e7391,0xf40510ca403f05d7e8,0x914da8351fada13e2,0x68ff5adc7fbeb1ff6d,0x3b8b19288e41cfd7fd,0x64e749ad452e7ec016,0x76a234325820804293,0x511ddbb374e84802c2,0x64faa805109b273a40,0xc64c0d90fb39104402,0x6724851bd5de5d4f42,0xe4ac9803720a48245d,0xfa1934104486922368,0x48857a144686cb1bd1,0x91138921223a859211,0xb298dbea4143270209,0x7c51d3924288a28551,0xd985a9350c9e08286,0x65a752724a521f48c5,0xe9552b19406128bdf6,0x26a424c52274512d]) (by decide+kernel)
def stopd8_81:=stops 40 [0xef0018eb001820cef,0x39c0068c75800d18ef,0x70af0018e1dfd0006,0xe0030569ded8200af0,0x5a37800ad2bc305695,0xf0bf5cb1bc061095e1,0x7f6c91ff095e15f846,0x5e002acbfc291ff09c,0xb7857855ce2bc00559,0xb47f77b1bf0ac7f77,0xfe00d3caf34f15b2df,0xa57e198ff8623fe178,0xf9cc8fe69b38af0069,0xf005c657b658ff86a3,0xb9e3f804d32bddf47]
set_option maxHeartbeats 0 in
theorem stopl8_81:stopL8 stopd8_81:=stopg8 (stoph 160 3019 [0x611863695f30880fe2,0xc30902af997418dc46,0x265315f32ec31bc30f,0x620061706128028869,0x3c6538329063806268,0x64973e80760c71005f,0xe995a1802194f732f0,0x1786131e30b81665a9,0xac32f40ebb6be62706,0xf95f32d832c032f832,0xc00cbf3c02f8620061,0x184fabedc0510c270c,0xaf985e189e185e1850,0x8521804174af4b9d5e,0x144f198200a218a01,0x89e3308f18541b32a0,0x198618564bd620a802,0xb1e3120af998a1988,0x31836a6a7f57c537a2,0x5b4d04dd43ef5331c3,0x8cc80419031998e631,0x19926b55510680cdf7,0xf666506649186a9992,0xf7ecccb264a106c37b,0x2666002f866586661e,0x8381bc1f8]) (by decide+kernel)
def stopd8_82:=stops 40 [0x91fc00cabc33f0dc7f,0x6549fc3d1ff0ec7fc3,0xbb77f1fc00ca91e00,0xbf802bc061f95e1def,0x1de01df4af00d9e57b,0x18eb0ef00f0eb0059e,0x25fe218ff8823f8079,0x185896e6058cb76098,0x2c6c0ef6d1605f8b,0x7785885196e6028cb7,0xe228feda63f8060146,0x896e6074cb70014657,0x57b258fedaa3f8e985,0x91a96e608d4b7003a6,0x6a57e248ff88e3f858,0x301aec0e7004]
set_option maxHeartbeats 0 in
theorem stopl8_82:stopL8 stopd8_82:=stopg8 (stoph 162 3092 [0x74f7bf69c7f8ccd232,0x99a0199e0463333810,0xde0999800be19a239b,0x199a837334c3348779,0xd33383350099903bd,0x47c0510ccf0cd50654,0x4f3caa99aa19a019ac,0x4cd80cd72587b874f6,0x466b95556bf461088d,0x1866d066c818cae235,0x4cd9038cb419b01a21,0x1ca60873368010c08,0x19b6233554d6bd4212,0x4399b84baa284250d3,0xd15da54d399b819b60,0xce7b572a69ccde0cd,0xfb59b337834421038,0x4cac52904262d019c,0x838068dec0161580ce,0xa9e8cdf2a7a32b0051,0x1c4ec28cdf007135da,0xd98ce0054cc8c50660,0x2bfe15dfb3784213]) (by decide+kernel)
def stopd8_83:=stops 40 [0x30c0ef40c09f40c0bf,0xb9898c0e7302265b80,0x69ae6103035cc20607,0x52c7f006181ce61812,0x82bd00be807f2a31fc,0x7309725b9814b2dc01,0xd52dcc0d196e60a8cb,0xa4b98404b98405b980,0x44c2c4b70060a73049,0x1130f72bc0300b139c,0x99f70773011fc5bc7f,0xf89a3fe258fe018089,0xcaf00226478898ab95,0x812bd83c095ec0ac,0x75877806075b05457b,0x308c]
set_option maxHeartbeats 0 in
theorem stopl8_83:stopL8 stopd8_83:=stopg8 (stoph 299 3297 [0x3f3d6dd97b0f5ff3b,0x15d906618b70f5f948,0x987af80be3b087afb7,0xddf895807e07b6ec83,0x312880be3709aa3718,0xe997bd69fbbd7ac9ea,0x7eaf885210aafc9e62,0xa79bbdea88b833bcd6,0xec5dbafb035e7b6895,0x7e6a5c42a0bc02f9,0x10accbe359b645c99f,0xf9b8a42c8650371f37,0x88d7fc00b0503d0bb8,0xf83a22e8306dc42c35,0x9acf8b52c97a7be94a,0xf017510b02e42ebb5f,0x6752642bcfcd2b4f22,0x2179a9788bd0bd0db9,0x4288be3dd1cf2159ea,0x35e8068be598a017ce,0x9faff8326e5a80be33,0x9d4b8860100be19d45,0x304564736c8bf3c553,0x8627805f0805f003f3,0x52a043220aa230030,0x980954f8ca475a0659,0x72dca24a2a9017c221,0x9066f5c405f2be6d50,0xc235f0b84c7c05f1b,0x54c4340067254d39b,0xe0ea017cf118218435,0xc6c38fc6271822c521,0xa6cfb0886c00f257c,0x1b84f14a977b0d7c53,0x2b10b8a2d178a548a2,6]) (by decide+kernel)
def stopd8_84:=stops 40 [0x89e3fb6b8fe01e0caf,0x1447f6d91fc015395f,0x2a8ff8a63f802af2bf,0x31fc026a95edb63fe,0xac48fc591ff15c7f3,0x7bc63ac3bc007b9d60,0xfc5dec57f6c5b2fc00,0xef0bd8afc611ff17c7,0x3fe328fef0a37e318f,0x6fb15e7ce23b1af8ce,0x45b1bf1ac7fc691fd1,0x64bf3410d52df1b47f,0xd044e4bf3d91fc4e4f,0xd2dcd04773411392dc,0x31bc7f1396d]
set_option maxHeartbeats 0 in
theorem stopl8_84:stopL8 stopd8_84:=stopg8 (stoph 123 2419 [0x68c821c01134642955,0x3467c2268d12d3296c,0x1b030f500e8f08721a,0x10e80c3975b38d1b0d,0x8668e0e0c619a380a1,0x8654d380c64a9a7953,0x7401c4d66d55407425,0xd3359315d807e0a134,0x8a62e21f85e3fc6cc5,0xea5ec0220a97b2beaf,0x5b1a3e07cd1e354eda,0x72f5b26028000b01b7,0xe3d33478d63f50140f,0x5623c0563c02b064,0xc14cd1f]) (by decide+kernel)
def stopd8_85:=stops 40 [0x8e63fe388fe27310bf,0xfe3c8ff8ee3fe3a8ff,0x8ff8fe3fe3e8ff8f63,0xae3fbc38ff9023faeb,0x439e22a2be204095e4,0x9065f897a6197fd004,0x38fe8e23fe428fe25f,0x79a5d8ff8de79a3fe4,0x63fe55845e44976116,0x5f976f123f9cd8fe11,0x85f97673617e5daec8,0x20b19ef1217e5de45,0x20204cf26d0020cf0,0x801120cf0020404cf0,0x19e0042a33d4001067,0x23d]
set_option maxHeartbeats 0 in
theorem stopl8_85:stopL8 stopd8_85:=stopg8 (stoph 189 2824 [0xf0a6019c4cc1ea5ef5,0xd38b1fefac64f3995,0xd2035b822a65f51100,0x34840b78fadab44410,0xbe1f57da79f3c70600,0x3c9d83e9f59434319c,0x488af870b7b5a3c03a,0x2480742c1469191f63,0xd2530a5bd8ff3490b6,0x8a069cd272be69301c,0x834a434a08e2230188,0x34b0111c94334ac34a,0x51034b834b41120cc3,0x801a621a601a5e6b1,0x402258699869915e50,0x685f4a0b5785755434,0x1a6e1a6c18381a6a1a,0x6023069c919a7000a6,0xc1d2efabc6a334e8d,0x3e0d3d0d3c008d0d3b,0x2f240460d3f238e68d,0xa6868904480d40006a,0x8cd4115409412aeeae,0x300194350c30783508,0x34d0bb6ba8a1a2811,0xba93514307c3508351,0x1348cd480d470d4623,0x243080bb2ba7a1a2c1,0x2cac352c3528022835,0x52ebae9a868c0d4c23,0xc210d3]) (by decide+kernel)
def stopd8_86:=stops 40 [0xef0020cf002020ccf,0x380102ae67801118cf,0x1f92fc0702ffa00106,0x8bf5058bf26d2c5f00,0x7e5a317e1de58bf2ca,0x73a3f88084097dd0b1,0xa5e800c52fc01ed97a,0x408097e01e2cbf0018,0xb65fa8905e880aa2fd,0x5e800892fc36c7f001,0x112a8bf45d545ffa54,0x5bcbf001825f8448fe,0xf87784197602e16e00,0x18f2f917c7f00f1a5,0x1760021cbe0010e5f8,0x871fc55e3]
set_option maxHeartbeats 0 in
theorem stopl8_86:stopL8 stopd8_86:=stopg8 (stoph 225 1102 [0xf903c57cd4d2515102,0xe1594081a760b34d86,0x657cd4f0d490d430d4,0xc1844079aa21aa019d,0x986a911984e1846002,0x7081f0d552be6aa06a,0xd5600510c250c240d3,0x42e5d7e3355c0cd1b0,0x1a70463b1834782968,0xb4102e1ab21ab01a80,0x1ab8184e1ab615561a,0x6af010e1f6a8369aba,0xda6b01dfd2a357c0da,0x286f90d71fc26da13f,0xc3804000370268e1f3,0x266b08eb82abac99ab,0x7c7499ac204cedbf1d,0x3a8e6f8e826e51d907,0x4d603d2a3584ee197e,0xac40530104b4d5f3b8,0xa5d7fb3aaab2e3bbb9,0x8ecc0eca0d205bdfd2,0x9d6f7f4ac501242ebf,0x4f22ad358c3588eea,0xcb4fc8aeea80411301,0xbaa3594f0b3590b5a9,0x7670692001613f22b,0x27754020841002c768,0xa401a30002c1936168,0xf826e5358c543e451,0xd6338d670d66033598,0x211dc118a0df23a50d,0x9ace066b486b4068df,0x1148f5ea54d3]) (by decide+kernel)
def stopd8_87:=stops 40 [0x5ccbf78f1fc21c7e,0xb0409def223f8b98fe,0x724b1de00b0409dc00,0xe00b703bc00e495e00,0xc95e007e4b1de03815,0x1112bc0161113bc00f,0x236578011b2c7780,0x26d0058ee0058264cf,0x5477a82c57a80058ef,0x7841962bcb7a2bc016,0x2bc0168c77877802c7,0xfd0b15fd00163bcb46,0x1e5780c8d2bcb07195,0xc064995e03244af019,0x74af00bb657806e12b,0x803172bc064a95e00e,0x192e57]
set_option maxHeartbeats 0 in
theorem stopl8_87:stopL8 stopd8_87:=stopg8 (stoph 336 3434 [0xe01b8601004c078252,0x806e193d4040001a23,0xa406d21cc0b8872029,0x480236003e81216e80,0x593a0290101f42b5c0,0x5a020909241b480520,0x20fab8b36ecb0810e,0x6800d022a80290e13d,0x83be03ba834a16ba26,0x9d00a4104420290411,0x6d617407523a722f26,0xb404181740161c3be8,0x843bd83ba0e0ee096d,0x1df81dd8375e7c2041,0xbd0eee780782424d8a,0xc1a54367c3d4431d26,0x9771601b84120df1df,0xb9192196bcdb7cd7a0,0x5e17c01b823691d201,0x3240373dac584dab16,0x404040006423b884c2,0x16c734d71e890e610e,0x4209a126fba3c0034b,0x641160090e8106d21c,0x9101f4ca45dc8f711,0x20ef00d2e5a2670237,0x403e8101247104a0f0,0xc4958f57b51002c1b5,0xc121d496101f4b4bbc,0x6924803400e06407d1,0x98163c103bc834c15f,0x879b711486724dea20,0x97296b1e0c1a6475a6,0x55f413ac0843204181,0x8268ef60ee8380830c,0x10616f441c06b26b8,0x84069a2536612e88b4,0xf9aa240830b6a39687,0x45b0201b802994d216,0x1a7011bc8f98ba4e24,0x6e1cb4569d4b1e14,0x8f8403700530825cd1,0xb9d1e181a7435a6d39,0xb806204702ba5bb9ca,0x7878700671c422f8e0,0x1cdfd5d2745]) (by decide+kernel)
def stopd8_88:=stops 40 [0xd404095e00404204ee,0x95e10610257fa0812b,0x610257f40812be3040,0x7803db2b401ed95e1c,0xc595e00314ad0018a5,0xf00dc65780c992bc03,0xf00202a8ef5000404e,0xfe800404ef0020318e,0x6caf012151da0132ca,0x806e52bc02be95e032,0x57809029a67c8f457,0xbd4482b54009076a89,0xf49057c88c57841c82,0xaf500036cef901c657,0x515ea0037e9de0036c,0xe007bcaf5003d1daa1,0x6f32bc064e95]
set_option maxHeartbeats 0 in
theorem stopl8_88:stopL8 stopd8_88:=stopg8 (stoph 217 3451 [0x711c6c8803e846e04e,0xc986c91adc1e15f844,0x11a3803700831d0126,0xb9b72afd3adced6e08,0xfbbe8dee143c40e0fa,0x84780d940353558551,0x60d9b2a3806c1f275b,0x365009b301b2e47cd9,0x66836640eb1e2411e0,0xce3426cd80360e7a93,0x7d0d943bb88cf1e27,0x11e0b4bb848dd0d810,0xc36643670361c2378,0x238000dc3668237c02,0x40941c6ce8101a8789,0xcf86cf0e01c4a2aa58,0x4a0e75294ed26d006,0x411c81160568aa0b82,0x1640aa6d101368414c,0xc1f601e281a7836741,0x69402503690368c209,0xe20a17493429536983,0x72936a436a0369c080,0x4daa230194116c1168,0x4803e8042968f16378,0x6dd777368c566d5802,0xa0dad00901de36b016,0x8f1c0f1a0d3e2bb406,0x80490829082807d905,0x80429dd5024070933a,0x36b8369056048003e,0x46a025036bc11d0025,0xbf928f1e1b6008ee06,0xba4cda01e48cdb13c6,0x3600337779]) (by decide+kernel)
def stopd8_89:=stops 40 [0x112a8ef008baa8ef,0x92bc064f95e00224af,0xdf4a8af00dce578030,0xa8af083545780f4a8e,0x1de1c6a8afe8a8af8c,0x95e00307d1de01bffd,0x3ee5780ca12bc0060,0xef01a3d19e01314af0,0x418b79de01c0420c,0x4af005fe578016f2bc,0x419de0020e31d600c0,0x2e15e02e0419ce02e0,0xc0041a669ce02e14e0,0x20c44ccf0831572b,0xef001067587784195e,0x2bc022f95e01e34af0,0x55ceb0ef8c57805dd,0x65195e1de0]
set_option maxHeartbeats 0 in
theorem stopl8_89:stopL8 stopd8_89:=stopg8 (stoph 255 1145 [0xda6d700208312fc6ad,0xdb20d802c00a406d20,0x990713f9d38db33c2c,0x63c903c88351000b02,0x432c836d036b820a81,0x51836e036dc36d836d,0x51a8c36e42fcabe5a3,0xd08e6e6a41e31a8e7a,0x859b86dd06d106da06,0x1a921b781b760a46da,0xfa51466db846db1fa5,0xa00c4378f265a46dc1,0xeb426df06d78bf09b7,0x31013700f0b36fc36,0x1f741e581e541a9856,0x6d780310120b020ac,0xdc11535285665b86dd,0xa5865c1e3608946a70,0x4716561a981b0678c6,0x2101a02cd836f836f,0x81b86065098dc20067,0x366e30241169b8a1b8,0x90600ce0401625f6b,0xb0ac06703acd8a68,0x1b8e09080603386a68,0x4f090400e21b4e1b08,0x45c37200b8d4e05121,0x41a9e37cd5003d7e53,0x9257cdc80329b861b8,0x26e59eaf890c1b941b,0xe61eaf8a6c902cd850,0x544005836ec36a0166,0x814d4121c33ac017c3,0x26e71e37341e5c1aa,0xa90dcf005f0d930d86,0x409b901ba057cdbc0d,0x5f2bfe3744017c310,0x357dce374809b8847c,0x86e906e4868b813714,0x44068b06ea06e806e9,0xdd51570914091019c2,0x3771a383b5b848b0]) (by decide+kernel)
def stopd8_90:=stops 31 [0x31f18ee0031f18ef,0xdc0021e31de0063cae,0x72b8004395e0021e31,0x1e3caf00dea578008,0xc758abc62bc01be95e,0x7caf0194a57801578,0x7806e92bc018195e01,0xe8005ccef005622ae6,0x5fd002639de005ccaf,0xdee578037f2bc03c89,0xd000719ce01bacaf00,0xbc03c395fd0f74019f,0x29caf004ae57803052,0x37c95e03]
set_option maxHeartbeats 0 in
theorem stopl8_90:stopL8 stopd8_90:=stopg8 (stoph 125 3542 [0x3c031020c29c901e02,0xd481523b46dd41240,0xa5c519e9020c94a219,0x877425f1b23448d0a7,0x58a6e091e091c00f03,0x4082d07e0076b06ab1,0x21e80161f2477b077,0x477b323b583559901e,0xa920c8aa4928078212,0x21155513e12340220a,0xc89200771c8813200a,0xa718d44551175e1244,0xe444d47c03700720c5,0x4950037359184921b,0x89a00dc22a879906af,0xca488aab298c849208,0x2361216e45557c05f2,0xf53612424b1ac31945,0x497ad43cd16892e146,89]) (by decide+kernel)
def stop_d_8:=((((((stopd8_0++stopd8_1)++(stopd8_2++(stopd8_3++stopd8_4)))++((stopd8_5++(stopd8_6++stopd8_7))++(stopd8_8++(stopd8_9++stopd8_10))))++(((stopd8_11++stopd8_12)++(stopd8_13++(stopd8_14++stopd8_15)))++((stopd8_16++(stopd8_17++stopd8_18))++(stopd8_19++(stopd8_20++stopd8_21)))))++((((stopd8_22++stopd8_23)++(stopd8_24++(stopd8_25++stopd8_26)))++((stopd8_27++(stopd8_28++stopd8_29))++(stopd8_30++(stopd8_31++stopd8_32))))++(((stopd8_33++(stopd8_34++stopd8_35))++(stopd8_36++(stopd8_37++stopd8_38)))++((stopd8_39++(stopd8_40++stopd8_41))++(stopd8_42++(stopd8_43++stopd8_44))))))++(((((stopd8_45++stopd8_46)++(stopd8_47++(stopd8_48++stopd8_49)))++((stopd8_50++(stopd8_51++stopd8_52))++(stopd8_53++(stopd8_54++stopd8_55))))++(((stopd8_56++(stopd8_57++stopd8_58))++(stopd8_59++(stopd8_60++stopd8_61)))++((stopd8_62++(stopd8_63++stopd8_64))++(stopd8_65++(stopd8_66++stopd8_67)))))++((((stopd8_68++stopd8_69)++(stopd8_70++(stopd8_71++stopd8_72)))++((stopd8_73++(stopd8_74++stopd8_75))++(stopd8_76++(stopd8_77++stopd8_78))))++(((stopd8_79++(stopd8_80++stopd8_81))++(stopd8_82++(stopd8_83++stopd8_84)))++((stopd8_85++(stopd8_86++stopd8_87))++(stopd8_88++(stopd8_89++stopd8_90)))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA (LA stopl8_0 stopl8_1) (LA stopl8_2 (LA stopl8_3 stopl8_4))) (LA (LA stopl8_5 (LA stopl8_6 stopl8_7)) (LA stopl8_8 (LA stopl8_9 stopl8_10)))) (LA (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 (LA stopl8_14 stopl8_15))) (LA (LA stopl8_16 (LA stopl8_17 stopl8_18)) (LA stopl8_19 (LA stopl8_20 stopl8_21))))) (LA (LA (LA (LA stopl8_22 stopl8_23) (LA stopl8_24 (LA stopl8_25 stopl8_26))) (LA (LA stopl8_27 (LA stopl8_28 stopl8_29)) (LA stopl8_30 (LA stopl8_31 stopl8_32)))) (LA (LA (LA stopl8_33 (LA stopl8_34 stopl8_35)) (LA stopl8_36 (LA stopl8_37 stopl8_38))) (LA (LA stopl8_39 (LA stopl8_40 stopl8_41)) (LA stopl8_42 (LA stopl8_43 stopl8_44)))))) (LA (LA (LA (LA (LA stopl8_45 stopl8_46) (LA stopl8_47 (LA stopl8_48 stopl8_49))) (LA (LA stopl8_50 (LA stopl8_51 stopl8_52)) (LA stopl8_53 (LA stopl8_54 stopl8_55)))) (LA (LA (LA stopl8_56 (LA stopl8_57 stopl8_58)) (LA stopl8_59 (LA stopl8_60 stopl8_61))) (LA (LA stopl8_62 (LA stopl8_63 stopl8_64)) (LA stopl8_65 (LA stopl8_66 stopl8_67))))) (LA (LA (LA (LA stopl8_68 stopl8_69) (LA stopl8_70 (LA stopl8_71 stopl8_72))) (LA (LA stopl8_73 (LA stopl8_74 stopl8_75)) (LA stopl8_76 (LA stopl8_77 stopl8_78)))) (LA (LA (LA stopl8_79 (LA stopl8_80 stopl8_81)) (LA stopl8_82 (LA stopl8_83 stopl8_84))) (LA (LA stopl8_85 (LA stopl8_86 stopl8_87)) (LA stopl8_88 (LA stopl8_89 stopl8_90)))))))
def stop_x_8:=toC16 stop_d_8
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_8:3631=stop_d_8.length:=by decide+kernel
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 167 167 3631 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nl:=3631) (nx:=stop_x_8) hs stop_cfg stop_l_8 stop_n_8 rfl h
def stopd9_0:=stops 40 [0x7ef87f04f8be04f8bf,0xfc408bf1211fc10909,0xbf1451fc10a297f887,0x2fc116b97f287f0528,0xc7f0429e5fd61feb02,0x3f82845f820a92fc53,0xa017f687f0568bf84,0x45f0e1fc10e2fe00fe,0xe30117c12608bf0af0,0x4c4117e08217c08217,0x11a2f811a2ffe022f8,0x9022fc8022fca022fc,0xb05f846822fc9022f4,2]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 1195 167 [0x5926a975fd5967cab6,0x858a4ac952ebf967e5,0x8b9557f2e9e552cf54,0x4b3eca63f076cf5485,0x19595e552ce59ca761,0x9ee3f4d591b6cb3976,0x9b16655699465eb107,0xba62d43e1944f45336,0xd72992b9e48136c9bc,0xc9ff2ce72cd88dba1f,0x872d43d5cf2b65dd7e,0xa6590ff64df3e8f39c,0x36460fea59573966c1,0xe9eb98fc56cf7f6562,0x6bd2594f9e4ad8b390,0x699395e5534b2ef3a,0x25957974d2cbb22e9b,0x94a59ce532b6ecb249,0xcaf624a3f67e6c1e65,0xf966c59f279c8b994a,0x972c97c93243ebfe72,0xabe47fe978e39d3d5d,0xa6ec8d9d5cfb6739d4,0x4f595ea6c592f5c7ea,0x78b52e59ce7c97cb39,0xe7b0656cb3c9de72b1,0x7c97f62562ca79cb3a,0x5fbc8c5cb39cfe77a9,0x3918ba659c3b67d9ef,0xe565739fe389ce5e17,0x90f96149a7d7f22fbf,0x7ce57f2f904e7c49c6,0xf3e6c49aa5fcafe49c,0xfe5f889d892b69527f,0x4b3bf2cbbbf9009613,0xcf7bfe4e96fc93ef2b,0x17cac4180cc126a957,0x4d5c809613fe4921f1,0x4c04b09ff22f9677f2,0xab9c80966725f27fd5,0x8be56013c262bba6ff,0x71d77d52015024ec24,0x48fcbe4a515f46ad3a,0x15027fd42429c34ec,0x27ff391f965d57bf9,0x59749501504c9d2015,0x45f2b1061efbfeabfe,0x9efab9015027fde27c,0xfc97c95201502c97f3,0x3e6d94dd9ce405409f,0x9a306902a4a6aff257,0xa59df965d712d49fc9,0x4dcc0d647f7feff29d,0xdff93fd14f8b395883,0xff9ca79cf9ca734ef8,0x6ef3a68aff549c59cd,0x80482a248aaaae59f3,0x49b5394da51694ea4c,0x39cb4735205493524f,0x69240483da496a2fab,0x2a3529f44e4a9bfe8a,0x39ce53ce7202419ce7,0x9cf8b3e6c4193aff57,0x56da7454dff90120ba,0xb39e59ce739ce739ce,0x60d32562e5c25354bd,0x9f0928a9dd43e9052b,0xce75532b1b4ba4aba2,0xa0d77ab665fb16dab2,0xaa362900a41e8b3d38,0xf2493a73a8a8a2f68c,0x736ca14c04baba73a7,0x9b113493b2ec567395,0x69a674a9558b39ce73,0x28b4d7567392cf44a8,0xc68d31a8dbad43e9a5,0xfd3792eea921689ca2,0x268402c859cf6baac,0x962acdb39764d2d43e,0x9339cfce4368e9550e,0xa67a836b68804d0805,0xe90da4d693ca56a95b,0xba2ca8c7a3728f1a3f,0x39ce739aa9e8922e89,0x4d36a522b396739ce7,0x54b3cbe9bd2975677e,0x92bfe797cb3656e932,0x368b3f3dbb6717676c,0x5eab92428b7a38ebd4,0xc97f3e63670a59f6dc,0xea978d28a4ff932e4e,0xb25fcdb0253aa2553c,0x466a34a2bcaed59d93,0xd28c3a36e8efaf505a,0x59dfa6de7fe49394e2,0x9172ce758ae2f5d97a,0xdcf7292b79ceaa6d51,0x49a52d34d8d3a9459f,0x914b254519f47dd24b,0x3a7fcd1ec6aaffe73,0x493a2c29c64d773c29,0xe248be56f694ea9325,0xfee9a693652ae79388,0xad41b4abaff28f9313,0xf351f64e9a2ab3df4f,0x91d26d4a7d2ab4b3d2,0x93745c51f1485d46b4,0x369628139ec4152b7f,0xd651e5167393a9b898,0xede3ab67869b8a3ea2,0xca836b3ec52520351e,0xdbba49222a10a85aa0,0x3d8b39f29ab6573136,0x5c7eacb329511a4ec9,0x59e9c3750ed44759ef,0x55da771edcd277f6ac,0x497acd8cfa962922a3,0x8cb54612ad3152ef0a,0xaa5f36ce652ce5feaa,0x4d17b17d46dd1ed49,0xa5069e7d88593ff9cf,0x1d2a1fd5bfacab9f2f,0x2965dcadd8c5a569]) (by decide+kernel)
def stopd9_1:=stops 40 [0x3a08bf04b0bd04b0bf,0xbc17e0a917ed8117e1,0x117e09117ec8117e0,0x22fc344117e0aa17ed,0x5f8215b2fc13c2fc30,0xfec08bf041ee5fb004,0x442fc35c117e08354b,0x22fc1722fc4022fc1,0x922fc14e2bc0022bc0,0x2be917e15e13a5f857,0x158fee423f857b42fc,0xf9523f9928fe6463f9,0xcbf0af785f86885797,0x70af2ffb05797ec02b,0x15f10bf0d]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 993 261 [0xe17699c2ec13ce7ab6,0x402061583d62a5d7f4,0x5f05dd84ea047e5822,0xd81778177160b2c561,0x8cf0bc44f60bc01602,0x3005b250b940b2c0bc,0xc02ee1fe09b96542f,0x40e00b603b6036403,0x7e0556052204ec0480,0x85ee05ec05ea05e805,0x9cbe0aa96c3fecf4f3,0x80fa7c12f012e33ed,0x42ee02f82c5f09dc09,0x83d82617d017c9abb5,0x21709e0090cd42252b,0x17d99ddab0b00b028,0xfe05fc272ec17e817e,0x33e3f2618081800a85,0x1818a86045815c015b,0x9807188fcef50c10ce,0xf0b0431709e4091008,0xa860c060a0b30b9d3e,0xb780b719e18401838,0xff97c30b030a03092c,0x299cbe1f569fce1860,0xea861a2a166013d012,0x71c545fa1a34a7bfbf,0xd8130012316cb089c0,0xc381554c2c23d1613,0x3301888a8620061e4b,0xce1898189167ffbe0,0x2ebfc45125d57df0c5,0x820560f68a8332053,0x13e013081239df08a0,0x8ac2c3150ae0b4bafe,0x14a6ebfc315058a166,0xb04525fe0e41182ac2,0x8092056e0740073ccf,0x8053e05240b09f4098,0xae70c5c0c58b276855,0xc5cb5618c8177818c0,0x9c31b031a2d7faaebf,0xa5d7f78a6812b92add,0x13f013181248add7fa,0x33dfeac50b3854bafe,0x62fab0c784c31d031c,0x13f81250190018f99f,0x62f86420b569d354be,0x814303e095008d962f,0xc8c0c884ed182f07,0x901b33d0668061c0c9,0x5010486c1ee01dc01c,0xc8167813799e125811,0xa864a26186817d816,0x4250642673618c8193,0xfe1950194819401938,0x97019697f865806563,0xc40cc00ff930cbc361,0xccc08dc0cc804200c,0xeaab0cd80cd40cd0cf,0xce40ce0f4be19b96c,0x2381f4ad4d93867467,0xde039403363a5c3e18,0x4c0047022b020a1583,0x2d0359a5c280024d02,0xb25db3abf42e902da0,0x89867c067a5833c033,0x68406822a1a019e19f,0x7e00ab80a20bfe72f8,0xc344038686770d34e1,0x56792b13604240d144,0xf8338041881dfb0474,0x8e008b0082c560f80f,0x481a401a399e1a3160,0xff0ae4b6140812701a,0xfc30e054eaa6ac2c41,0x9b81a601a581a505f7,0xa03834f2c1a701a681,0xa9960d48f61a88ff86,0x86ac06aa06a82a9861,0xa1f0c11e150d5c7ff3,0x45a04181b07c4eeffe,0x9bfe1ac1dfdcb155b0,0x821606b606b406b206,0xc067475d823e1d4ab4,0x3c35c2c11c8aeff072,0x2024f035f035e035d3,0x36033dfe2aa99b6c28,0xb1160d845434f03390,0x150d944c36403632c1,0xe1b499c36803670366,0xc49a87c12b012015df,0x6bfc1cc01b40c0cf00,0x796ffcf6961f0ab457,0x954f97c14613f06d46,0xb00daccfb050604a21,0xd442f86da5935650d,0x53b0532029617fc997,0x51cd5de70db80cdc5,0xa0b07c8ee0cf80c51e,0xd014201291a845c041,0x6f0c5f0c3c76162815,0x3382580242394efc3,0x6005200dc84c371037,0x142812981f5fdc5f05,0x157015001ba01b999e,0x50bd05fc3e16d9bf8e,0x2c5f0bf80dd84c3751,0x620327037903780377,0x36029a67f265c37a03,0xb2e1b7160ce4553705,0x36a7a0d015fc0a49ab,0xa102860254357039a0,0x19402c2ff1d982af02,0x8014fc0a70d132975c,0xd201be81be01bd80c,0x36c3fe0d080c580dd0,0x55c117810717f839c0,0x5280b0a1c09900954,0x7606fc056c05600544,0xbf8aa617a816e0ff85,0xe18801c101c081c001,0x65834f25865a062a3f,0xe03843386b006a4070,0x54d504d6497c36f036,0x58ec4c25325c25fa5c,0x2b4029e6704b40488,0xe070c070a02da02ce,0x71607140712071007,0x11a8118010797f8718,0x132812b011d1413592,0x681588151814a81440,0x172016e816881c701c,0x28180817b017801750,0x1c901c881c801c7818,0xa819d819701ca01c98,0x1cc81cc01cb81cb01c,0xcadfeffbfe1bd01cd0,0x23123912e94a90df25,0x2aebfc1683c0a819c1,0x2c051204cc04ae0476,0x5bc05a40564054805,0x78065e060c05ee05d6,0x4873a07383b0e6cb06,0x762a69c1cf9a873c4f,0x3f06ad83a035fb5628,0x8ac55423303a203a12,0x74c4bf61d281d201d1,0x87500768d5f67874e0,0xa03a9358b56d846867,0x8183ab3d1d83573c3a,0x58dc1d702c3ad25875,0x2f587567a3758316ad,0x6061d816f075e58317,0x6060e900ec40ede874,0x40ed0b061d981d901d,0x3ad0cdd5f6be5630e9,0]) (by decide+kernel)
def stopd9_2:=stops 40 [0xf2fc2bf917e202bcbf,0x15f38af0015e57800a,0xe5aaf8bf4db1fc10fe,0xc525f17ee4e3f96a8f,0x8ec8fe3b2f8bf1491f,0x1d71ff2adf17e64e3f,0x286f8bf1551fc6d47f,0x937c5fd07c5f0a18fe,0xd17e262f8bf7c10bf0,0xf17e41f17e51f17ef8,0xf17afac17e49f17a49,0x2fdf522fc275f17eb1,0xf867c5f868be2fda3e,0x60f8bf7c2b65fbe785]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 476 949 [0x22ef1a377b36c893a3,0x613add3074e55bd44b,0xe555388bd79e8c6492,0x141a76575bbd193486,0x52b9f7fbffe9a6b3e0,0xcd5b3dc746ad2614c2,0xfc1d2b54b52b7fbfe4,0x286ae1956216aca528,0x8b9e1ab8655b06a56c,0x7e56d9961fef3e8c95,0x8aadb1ea2164e255bc,0x52bfaac1a7c82b10ac,0xa276598fcac5b2aaca,0xdd64b5ac6adbc6eb25,0xc1c6abb2b4cd5eceb8,0xe0ed3fd2a4e2d45e7e,0x2e9f56dfb3e559189d,0xdf5651f83b3fea8a1f,0xf5552162ab254bafe5,0x3006825483e8b2dfdf,0xaff548594b214bd1d8,0xa975fc9caf84a8fc1d,0x16714abb39ae16958a,0x6ae72af87abfc9d9d5,0x6d4b564a9547d18bb0,0xd95214e26cdc567abc,0x57fb795722a4a9b0a1,0x750fa74a84b735a156,0x742ab545db128934ba,0x4bbb67c74552b9f62e,0xd52eec95958952f1a4,0xf96eacf270a4aaffe8,0x78e636cffb75724931,0xb6de8bb4b226971e4b,0xdd1d10bc98dd8e7ab9,0xe9576889d4aaffd5a9,0x91a4fe9d2b12c131f6,0x4912f657ab51849d4b,0xa78916c9ebcabf8ea5,0xfd69f5aad2b9d36b53,0x2ce72a9c654f6e3ec8,0xed9a567aa2ea956e09,0x4a6a90b57319754a3f,0x9c9ea2a65f7253e2ed,0x2561a6c5caca967d8a,0x6f59c8b54a229526fd,0x9e876527b515bc4a97,0x2864abfe4a95be2023,0x64ea4aced2]) (by decide+kernel)
def stopd9_3:=stops 40 [0x6a97fd9f17ef83dcbf,0x5fbe885f86bbe2fdf0,0x57807c5fbee45f887c,0x8fe39e3fbe9c57807c,0xfec1bf60fe4723f9ff,0x7f40d17d40217c20e3,0xc276817f41617e4a81,0xe8782fe8522fdb502f,0xda502fe8222fd9502f,0x785f868d02fe8542f,0x7a05ff6a05fb0a05fd,0xc8bf1140bfa110bf0d,0x38af0140af0140bfa1,0x12610bea1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 569 1054 [0x62b0a192b7f8a4a876,0x9baa9ff0b9c3fa92a5,0x87f3a34eb092297cbf,0x54da55a4ad392a9564,0xf397f46a95b2c92579,0x25bcf4cb492b7fbbd6,0x2b7aa2554a56a65ba4,0xdd4e54e94ed4baffdd,0x56fd5e8d6735136131,0x9524d12f12ae1a5dbc,0x555f52a632ce2728d2,0x77a951f83de9bffd4a,0xbd4a1554c9f45be4ab,0x4762c9a5a87ab9bd15,0x83d6ac50ed9e59f79f,0x643b3895b4ebc56f3c,0x71ec180cc3fe12cf27,0xb203304a9ac6e436f4,0x9e46747c9b60198233,0x72e2ce736cbc406633,0xe8ec1dfe4e2ce739ce,0x51663e5626e4128d3,0x3ba256cecfc745af3f,0xcb39c9a5adc52a57a6,0x9ce458defacfb2a5f3,0xc9966a59aa0f84a4ed,0xacd2527c9b2c984ab4,0x8f255ac4f5f4a91b94,0x2c4b78f2929c78ed58,0xa562580a575f69db2b,0xa3e62d7d1d9328fe4f,0x952b329448d2c131f8,0xbc97fd5dfd9a480660,0x3267d2993312a8bf43,0xf1cd33ffdf548594b2,0x3d2aafe5d5e14f7c97,0x1b9521729744952957,0x67a40652c255e14dff,0xe6d33a946925298dba,0xb9570b97adc4aa7f54,0xe5d5e24b93faa7377f,0x2638762ce8d2e12aaf,0x8e2f75a978ada959c,0xff633b011c56e93e30,0x76565e95755260c93b,0x656fd268656bfcb391,0xbdb531585b498fece5,0x2296a9176925ff6af9,0xc98e1263b7ce971672,0xbb368e7929aab124e6,0xee5a9b71126f67d7d1,0x480cc67484a3f704df,0x330592aa6ead4b44df,0x880cc1b5cc4dca5120,0x98f4a7727826ff7475,0x4a94af4b6498555d25,0x198c8e739c9f4a24a6,0x58fc1fb4dfe4e01980,0x76cf71a39b35ba5f25,0x6428]) (by decide+kernel)
def stopd9_4:=stops 40 [0x8fe9ba3fb958fe107f,0x5a3f96d8fe9a23f934,0x4997d95a3f9a28fee,0xe12668bf1310932fc6,0x265f900932fca04997,0x49d22fdb04997e13a1,0x17ec824cbf093f05f8,0x93a85fb40932fc24d1,0xf849c42fc35c24cbf0,0x4997e127c8bf101265,0xe0939c57800932bc00,0xf1848bf1840be1850b,0xdd1fcf0fa787f18b0b,0x185f8c09d2fc3747d0,0xca45fb6]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 546 251 [0x2360042004323f12b6,0x7d18760108010cd43c,0xd11f83b09720b12e05,0x412f097ed58a25d825,0x300544bf04be3d612f,0x30c7098409825ad9b1,0x4c61c1898a2a2621e1,0x7158bac0472cac2370,0x992784c815010c0c4c,0x4cb0d65611c0265118,0xd258a1d8313300fb14,0x47e133854042030c4c,0x6c4752b15d2ab08e4b,0xbd43e189a047e133c5,0x2691ec51344b064754,0x83b5bd43b78ceec186,0xa809a64b064c300865,0x17a40422c47509aa09,0x639583c81fc4cb03bc,0xec1c7e762d8396689a,0x135c1358562876f6b2,0x4be04d904d803e1d95,0xbf83260b6543010c8c,0x9a877c043051368b07,0xe07908c4c02c180840,0x804205136c0ecadbd6,0x802c0bad83163f072b,0xdc6260960d7244dc3d,0x50ede13780ec26e8af,0x71330b07e01088fd6f,0xc3e26a8269867099a3,0xa404204b703f626e1a,0x371b84bc03bd04b916,0x841380137c131c130c,0x9a43823a08ea138813,0x4e404d704e335896e0,0x4208ea0c323a84de0,0x5611d847547e12f454,0x27311c19404e505d6e,0x384e904e82c6862738,0xec04eb004e03e789d4,0xe09dc67808609da384,0x8e27881809c09e009d,0x9d2060f28e13c80ee,0x3d813d40f13d0b09e6,0xe4010813e0de913dc1,0xa58313f013ec13e813,0xe1d89fa09e6047c047,0x85a62628006c4ff04f,0x405030314089450115,0xe1b94506050513d850,0xa1009e80480047e0a0,0x30142c14285558a120,0xa1a46284160d3cf14,0x414400130143c1438f,0x9828a02898e1448144,0x160515050905082c16,0x51a05190518051705,0x1f051e051d051c051b,0x52305220521052005,0x280527052605250524,0x52c052b052a052905,0xa5c0a12582d333c52d,0x80a640a620a600a5e0,0xd814d470a680a66009,0x14e814e414e014dc14,0xfc14f814f414f014ec,0x95cf15081504150014,0x4040904cf150c8fc1d,0xb15c2a302a282a2161,0x404b2a12099ea8a8e0,0x2a582a50e152415201,0x802a782a702a682a60,0x2aa02a982a902a882a,0x31558b3bf612102aa8,0x2a20a8a2a271c5572,0x55a0243356e2ac82ac,0x815145c145813d4358,0xba5855c055b25a7c55,0xc2078ac00abe0abc0a,0xc607871588b793fa8a,0xa2a28c0989ec04880a,0x1e1594b61f68ac80a8,0xace462b3]) (by decide+kernel)
def stopd9_5:=stops 40 [0x1888bf18c8bf19e0bf,0x344bf1950bf18d0bf,0x1e17631e17e1861763,0x8b8fe33b17e31817e3,0x85f89e8ff906fc83f8,0xbf1030bf1910bf0d71,0xaf0030af0030bf19c8,0xf89a842fc24c7f1938,0xf0cf1fc33c217e26a3,0xe2323f8a08fe28210b,0x8610bf2e51fdc1c217,0x54217e3363f8618fe1,0x217e14e10be1d51fc7,0x21a2fc4c4]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 719 1384 [0xe4d4402711c9527656,0xaa2dff2f1555d14d24,0x2de1c3ee90138ca2bd,0x1f05df20f1d5be9dfc,0x4e0556b277f4ed2960,0xb21f7f010c3659440,0x804e25e43bf8adc04e,0xf1f2a870f3df20f1c,0x71dfcdead25f96ffb1,0x2ab853892435127402,0x87ef80861aac04e3e2,0x20f1d59009c106db7c,0x5336193159e573f44e,0x94dd90caa6dd43cb92,0xc878084046d0f829d2,0xe55361e5d680ca1663,0xb48a754483269d6d87,0x21151155e29e49292,0x7d3d13a9ba5d2b98f2,0x54d699560f20239293,0xa5e2754fe04f5493d4,0xc8d626fe26131d2a55,0x51a2d7390f2026c011,0xb514abca9f49340473,0x45856a55620c047032,0x927d2b13ae64fb494b,0xea9562cc7011c8f225,0xa9d09fa90e53d16541,0x683d628b39010c5c9a,0x2becf20108b29d8920,0x9b2048bad5679383b1,0x8487256393b41b079f,0xf63297224ac4809c3,0x147201382c87d18711,0x4dd4e7254558b0acf7,0x22942972a4c94d14d9,0x39ce73d13093e90138,0x90f54aea2d6ac5ed3b,0xd837c9024c949b49c4,0x48924f9d181261a487,0xd44dd1b71ac812637,0xf47d49a63fa32b7349,0x1e8d2adc6a387876f6,0xfb66279a5521a89ba3,0xdc68a328809c124db0,0x56ce9cf3490d44dd7b,0xb5268b7989d4946bd2,0x4b91544fd6eb41e377,0x70d16e94e98f9827ba,0xf7491544fd1b140270,0x404e2a267a736921e3,0x9532ac4b24b804224a,0x1a0f243e7461e0270,0x1380f0f1c04e0da48,0x51b32a88fbadde9d31,0x87fa490f446d145461,0xc52dd202119ce74ed4,0x4e08273932925098f2,0x2b68d87c1d13804e00,0xc901080f1c85a5498a,0xb00da2b143b7a37097,0x1bb956e15b8d01f627,0x9280921c2d2b95729,0x390b57297a3b07996c,0x4dca46eeb5bb507655,0xaa03c403244f60d3ce,0x2cfa30c0630a57e69f,0x13db2ce7394ed9018c,0xc3d73946f1151d8047,0x2b6995788047184a2f,0xc9bf8b2ad89c41d895,0x4eade4f914d9723598,0x43c804323f12b6d4de,0x687cbd2a9ec59010cd,0xd3c4156ed2b26f21f2,0xb255424074326010c0,0xd1876201d02010c20f,0x95b10701d0010c2c87,0x4208396a1e021051f8,0x578544687d5559c9c0,0x62caad125280840717,0x54aac021041e591f47,0x4bb8d62ab12b14832,0x76cadafa3b1bcba2b3,0xde5d47e7]) (by decide+kernel)
def stopd9_6:=stops 40 [0x4a10be2810be2810bf,0xc217c40217c40217e1,0x42fd6042fc9042fc43,0x5f84a45fb6085f84e8,0x5fa2085fb2085ff808,0xf0d1085fd4085fb408,0xfec10bf6010bf08f0b,0x20217e12217e1ae10b,0x215e00217e13917e,0xe35a3fb9d8fe12715e,0x5f95f8fe7d63f95e8f,0xd22fdb05397e13a14e,0xec829cbf0a7f05f853,0xa85fb40a72fc29d117,0xa7]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 705 1551 [0x40ca8402186d83010c,0x7ebb1a18a830c5246f,0x8b418b001cc18accf8,0xe6d83010c18bc18b81,0x31019606301a202199,0xa8618d018cc0c63206,0xcf631b8039831b031,0x18e801cc18e418e001,0x32c31e81c63c0318ec,0x41900d463f063e004,0x14258a430108190819,0xd68ba81e6061e0807c,0x18ac87ebb1a3462a1,0x86021032203219601f,0x80210d101f072e4b54,0x23832300f38322830e,0x2401f018d819207063,0x268326032583251619,0x832800210327832703,0xd4653065200422c328,0x1549c04206550d1950,0xb0ec64a39cae7683b2,0x96457619603632b832,0x32d06e5ea2ac89d271,0x6196c563259cd57374,0x99af68d29b14c632e1,0x1432f0ad9dea32e8ef,0xb0f1974193030cbe73,0x632da8cc40cc20cc04,0x269cbd4b6c66403f86,0x82c33381e333033283,0x1d8cd27b4294495466,0x994e5a866b0043066a,0xe5a61d4242a9b60871,0x83090b1010c15b87df,0x195066c06200d9630d,0x5866f066e0196066d0,0x10c36fecf572b5d85,0x381ec319501938190c,0xc146721c338802183,0x19d419d019cc19c001,0xb0cf00719dc19d8355,0x196dbf7d0240fe03ab,0x48e286210d5630e002,0xe833e033d833d1619e,0x7e004306702587f633,0xeced7295d7d0cfe386,0x64406380043062c3b,0x31a0019c014655064f,0x566d324682068113d9,0x19751f898487c6e589,0xf303418021030989,0x5868606851c0f38342,0xe418b4d6ce57275d75,0x41a1cd430108190018,0x99801081a241a2019c,0x609c68b151a281a241,0xf0daaaec3470346834,0x7310fb71b8fa55a40f,0x3c745d4021030a0719,0x49834903488348161a,0x6940319f8d6d87863,0xdd3b92aeb680420689,0x905190418e818b8d6c,0xafa4ea6f235cd29c68,0x1384f63790a011c4f,0xce607194018ec0f8fa,0x9c9c69706960695158,0x6d6b185c8fd6943e3a,0x3c38ca96dfbf37b6bc,0x9803c68a0674065106,0x119efa318d3258f246,0xb0cc00d360d3471743,0x3776f5f4761a741a70,0x46e3a9341000dc557a,0x5409b1a78006836c1f,0x1030c051010c889b18,0xc3399aa97c4d759402,0xa8418d81a8018a81a7,0x31e80218317961a881,0x9c40e1f2c04206421c,0xc19d419f81a901a8c1,0x69803c697251a00010,0x4b34820200da2b35ec,0x12c98dc712a9325d2f,0x83540353835303529b,0xc45757402103550354,0xd560c4c2b34ccd43d5,0x60cb20d5c0d5a0d580,0xd600d5e0cce0cc40cb,0xa0d680d660d640d620,0x8600860d3a0d6c0d6,0xdc6d2a9a0810180840,0x543b5c3d75540211e8,0x6e7958ec1e787706cc,0xf469d83cf1ae05628d,0xcf1af01aec1ae81ae4,0xf828d7c0d7a5831890,0x611eb79e3608360035,0xd8a58370d882a36183,0x46b903cf1b1c70d8c0,0xb2896364828d907a35,0xd51aec189470d96471,0xb1b308fab1b20f4760,0x6367961b380f58d9a4,0x892c6d02d1fb50ec2c,0xc6d3158be1b48b6a36,0x4faa36a961b501b308,0xb608c6c206d7031b58,0xd51b640c51ae4577f1,0x1aec1b6870d922a2f7,0xa36e0e1b6cb69f1b10,0xd9a462a]) (by decide+kernel)
def stopd9_7:=stops 40 [0x72fc29de1761829cbb,0x5397e14f10bf0d70a,0xaf0014e5f853f22fc4,0xf9a1fc29e715e0029c,0x8f61d23fa678fee123,0x625f8ac8f62b23f874,0x98d82fc2344c4bf242,0xb0bff848bf131585f8,0x8c8bf4e11fc7447ff8,0x950bff8d0bff888bff,0xf8c0bf16d1fdd047ff,0xf0f51fcb047ff9d8bf,0xff938af01f0af01f0b,0x99345f9018fe40668b,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 485 1725 [0xb6c146d806d12dc656,0x6e006df06de06dd031,0x7562958047230c6e10,0xc3b6b8fc18a37101c,0x31b28f47005817dab7,0x2918dc83886e306ce2,0x606dd03b0dca2b8e36,0x6e73ce1b7817d1b86e,0x993e36f83658dc6c80,0xda13c5c1c71b8c8f,0x593543748374118d8e,0x371037006e58da847d,0xfc4ab830dc37303750,0xc3b02d42be8c6e1058,0x54c0a2c5450a28cf8,0x692de4e36f65438cd6,0xb368130138dbd838c1,0xd06ec06eb2d2afedf5,0x7811b71bbc546ee06e,0x37891b7b32ac14603,0xb0637a837a03798379,0x5614691b71bd855fda,0xdf00dee46dc9aa011c,0x37d837d037c8023818,0xdf847bbb2e828e236e,0xb2fe01d037e8375818,0x2cdc6ff06fe231bdc,0x87fafe37c1633b8c70,0xc6ec070233ddaa380,0xd9a38181c7e0a40b76,0x3c7070706070507040,0xe142b6c70913d87082,0x151c300a441c2c37e8,0xe5ec1a79e38702c70d,0x240e220e200e1e27ec,0x407132c28e180e0a0e,0x1623f076573c715071,0xfc717158a2c70633c7,0x6400f81c605470f05d,0x6d8e3617ef8e340b1c,0xb8e3c0e3a2ffd1c705,0x76c2921c39002c71f1,0xa38c0390838889ba33,0x8c51c8c56e4ed8e447,0x3930adb1c942ee1c90,0xca0d6ac50ed18e4e7a,0x563872a03f0e522b61,0x3961efc3918285260e,0x36fe776c72e1c3968,0xf8e62371cc00e6c72f,0xcd0347332c1db1cc8a,0x80e3c2be1c3c173e31,0xd870e6a0e6058370e4,0x1c448c70d2c3838e1c,0x2c18e4e0e3e7871915,0x39b839a918e6878731,0xc601c4c142941c39c0,0x58063901e1c681ce41,0x400340e6a047320d8e,0x51d18e6e39b8e6c0e7,0xe280e1c1b1c208c29,0x7c0e7a0e780e760e2e,0xe800e7e0e5a0e500e,0x961def0e700e840e82,0x47a31cb80d51c54142,0xa5c545cf8c2a60b82d,0xd1d83f0e8647fdda30,0x8e0e8c0e8a6b147443,0x54e17cf8fca8e]) (by decide+kernel)
def stopd9_8:=stops 40 [0x20a3f8829a2fc6647f,0xb747f3471fcd1cd17e,0x489a2fcb147f2df1fc,0x40d17e50d17e1223f8,0x1a2fc234d17e48d17e,0x1a2fd91a2fd61a2fec,0x1a2fea1a2fda1a2fd1,0x45ff6345f87b9a2fd8,0xbfe468b71068b70d53,0x7f3538af0068af0068,0xf1fdd2c7f4e31fdd24,0x85f9227d2fccd46fca,0xe35e50bf2908bf27d5,0x283ae5f8d78f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 583 349 [0x1d83f7b0fdc2e49da3,0xa583a503a485c7483d,0x74e05f0e9a0e98263,0x5505ad87ed4750074f,0x981f8d8ea40aa8ea20,0x83ab03aa91dc3aa03a,0xbf5b51d64363ac03ab,0x75a1518a08ec185305,0x8eb847c75b1d6f2b14,0xd7800dc0ec3ae8af9b,0xb002bb1d7c3170a641,0x8ec437f429a07613c3,0xec85831d8c57c3a402,0x9c57d18ecc38765358,0x8ef0a62e14d918761d,0x29c0769231da02e154,0xd80ed60ed4478c3f80,0xb783b70a8eda0e940e,0x23f760f863b883b803,0xa0ee80ee6787650772,0x6f4197076223f9b8ee,0xbb801b814e8e1dd86e,0x5b08c7793d8a3bc03,0xa01da801001d7c0f50,0xef4053c471dd871707,0xd0cb618ef879d8ef60,0xaa8763b591f9f1d301,0x1dfc1df81df4cfc7e0,0x2e78f025b1e00b7b5,0xa97175f0f065bc3c1,0x3dd8ed867c74d3c3c2,0xe05560f0c6b147853,0xb8028e90055f0f100f,0xf124a3bd0dec0cb83,0x20aa8f1617f0f14377,0x1e3870f1a0f18678ee,0x71e3c9458ef60eee37,0x62cb8e940f2047fc99,0x2c7601c30083a911f5,0xf2403d00f22463b18,0xef03b588f40558053e,0x82a5e31e4cf47892d8,0xb1e581e54cf8c5f0f2,0xfeebe3b2018f2e7adb,0xc7993cec5b07e1e606,0x879b2c3cd16c772230,0x53d1855a071e70b7af,0x4038602075503d5074,0x7e1b88f607f2055c05,0x7a31e741e688c78707,0xb855e05420eac0e8c,0x3c0eae0e9c7a31447c,0x18ecc371d841d9408f,0x1f477a158015103ba1,0xe41e80163bb03cf861,0x78a07a10789058be1d,0xd3d1b7d63cc01c78f0,0x4c7074f03d60747016,0xf443875c060307580,0xea0ed20f4a0f480f46,0x8fc07f4056205460e,0x500f100efe0f4e0f4c,0xf580f560f540f520f,0x641d40563f0f3a0f5a,0x23f8ef42b202a4031d,0x3ec1c6dd51eb8cf14c,0xb007af13cf8dbd834f,0xd1b7547b207b12cdc7,0x68587b3236f9f1b70e,0x131eb85618f6a27b0f,0xb168f1ecc947b107af,0x1ec01ee0547b72c3d,0xb91c0e111c263551ed,0xc07bb018c131ee8547,0x68f7c009617c7bd07b,0x86617fe38c6009ca1b,0x32780c805ff33a680c,0x3dd0ac72f080c83fe1,0xf005401a07bf0c0330,0x5662a3e10e1f04b371,0x21e8ec1ab1f0c359b8,0x9957fc23e282d5ca3e,0x23e383e30e0f708e6,0xe60d547c905faac7c8,0x654d0068cc31c63104,0x2c2]) (by decide+kernel)
def stopd9_9:=stops 40 [0x5b65f8728fe50394bf,0xa5f87d8fe1f650bf28,0xf8918fe5048cbf285c,0x42dd2fc5fc7f17f285,0x50264bf2c3f942c5f9,0x92285f90285f84c8fe,0x8b0bf2960bf08d285f,0x888af2948bf6c50bf2,0xc50bf2950bf6850bf2,0xc50bf6050af28f0bf0,0x917e52215e50354bfe,0x4a3fa738fe00a15e53,0xa748feeae3f9f88fe2,0x905297e1fa3f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 835 1994 [0x9900a46780cc1831d5,0x66152ee5938aa0c60,0x1e8f1d8d0dff06304c,0x913c80a4167f014033,0x8267eaeaa37d6a5417,0x628e46926403306014,0x1e58641b372300861b,0x9a8d9076089a412753,0x8cf2311b7495201386,0x40271ac754ac4e2013,0x320f8ee2cff4656236,0x13279bee620bad46d8,0x892737b18956f9f1ec,0xb7b06596d688a21cb5,0x8ee2d595856813bc4a,0x1b85e6e6f5a263e452,0xa1006e159b92792a40,0x56cd00dc2f37d4b856,0xbe7500dc36c1b7257c,0x30a0321dcde26aa385,0x93fba39a625408d02e,0xc0201712894896497c,0x91dc9ac5a8db480461,0x460202985e675c029,0xc41e5520640080fc64,0x5b111011877880400a,0x853b958ed66741fe01,0x404608053339c9214e,0x94d44808c18958eece,0x454c7011801a8c944c,0x1877a3806e58d0f2a9,0xcb68d0ff40adc32901,0x640460806a23989e0a,0x96531c198333f808c1,0x131f5a9b6a352921ec,0xdec1aa0f4891717b49,0x2989f1cd7c680530c,0x59e6932a79343c99c4,0x4e4ca94b2549c4dcac,0x218320947b1389b921,0x4a591b4e955327100c,0x527372948dcf209475,0x2dd7a72654801a16a5,0x6e1373104a3f880373,0xffed04859354aa9900,0x2ce4825b967be0cc99,0x4752a0cc9901c02209,0x93913cd3ed240d1054,0xabbe15c0d52ed30536,0x9af4de16a88ab63ade,0x87be739c89d4a84b14,0xd21e932092b8e0c809,0xc7b55c4a78b942baa5,0x55b5d4bb481e900461,0xa780372c19bf50f545,0x849e4023151755c80c,0xb64251d50118296032,0x490752c04609a5bf83,0x5aa0230ef45cb159fd,0x557d1712d4635b953a,0x29b7a0cd0601182548,0xcfb9775a3755396fee,0x640762514de44b2495,0xec8dcf20947f1008c1,0x62fa4322ebd066c6e5,0x19c02194b3a9dfe801,0x2512556b2ab3c9ba34,0x90ff80ae4aa9be96e4,0x460210a69771b57035,0x965e2592492e96ef12,0x54b3c04625c860ce86,0x312a4128f66eb15492,0x5202312c19e03201e4,0x1c19f02449315366eb,0x815d1993c124651595,0x6e624c8b5c856a1ff,0xb708806e790252a5d8,0xbad4b7011837a0d019,0xd07b417945fd034205,0x344e51455dad157459,0x510b445512144ad4f,0x2bb32a76a5c02309,0x2a44a94ab8faeb2840,0xd33134936137525942,0x824c24ea5da4b30531,0xbd1d8372a59f712ce4,0xe22f95834f3c85ab14,0xfc95b14ad59f9713ff,0x3d52b65c4ff958bee7,0xf20ff65e8ed9010cd4,0x4af8ade796b562876c,0x52499969c4e26e1d9c,0x5e63e562014cf4760d,0x2a94cea483b1380533,0x52c8db7cac65]) (by decide+kernel)
def stopd9_10:=stops 40 [0x22fdb05297e14ab0bf,0x14b50bf6814a5f852d,0x45ff60a52fc295e17e,0xe42017e00294af0a5e,0xc62c7f202aa5fe588f,0xcd97e5863f903452f,0x2c52ff2cc7f48b1fc8,0x8817e3723f902c5f90,0xc2fc8582fc234817e4,0x2fc8522fdb102fc82,0xc2fc3102fc8222fd91,0x5f900f72fd8102fc83,0xe3f8938fe78e3f9088,0x358ff96e3fe5a8fe7e,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 766 2223 [0xa95c401a0da4a5cd95,0x147c9be4401a095b6a,0x7137f88b326a958b5f,0x402305d2acea53a532,0xeaa0329e8f9b0fbcf3,0x7eab3a97783272badc,0x404712a4ac5e9e6951,0xf4b92a63f106564893,0x23119a49e49f4a44a,0x5e351d891494f94552,0xe4d966402e84e6f9c8,0x3310880764fe594f8f,0x1ac4f2c9b2a32b39f,0x2abe8ec1aae700d66b,0x9fcb31f2379bfc8a5c,0x4cd1172566521f40ec,0xd35596f1f83b5feed7,0x750b5b8807523f9369,0x527f2f8a0480845880,0x396a1ea95a59a4e566,0x1b40fdb7cfa32b388,0xcc4e269449b4e88ff9,0x52b6e2163f064ac6ec,0xa010023695698ec1f9,0x7e09c7fcc9c5d3258c,0xf26caa727d395a9cc0,0x14af49d14e298927c7,0xd95715310100e8984a,0x3b12ae7675900a6164,0xcc7c8d957f402311f8,0x46c38c9700a66b014c,0x412ee3ecad37e9ce5c,0xf02cb880cc2226a154,0x5d09e608022b0af40a,0xa32ce5deb01602b4b6,0xdeba895b2025047f34,0x1ba75881ea004a332d,0x4a09d6014cc80b01c5,0x8a659191ea56991fc0,0x4b29c83bc339711b56,0x5808fe5917ac04a0da,0xd2eecae9a41eb31240,0x4057e057c2b4a574c,0x60d89f4cb75509e808,0x55ce75a4907b0c2901,0x806abd297d374b8afa,0x6ecc1ea0577509ea05,0x4ea40200451b8eb2cc,0x96b5298c816c32ef76,0xbb8fa7cd2590100288,0xb04789169e5444c7a,0xea73963c89afba13d8,0x279b824a807c032007,0xbcbaafa65807c0034,0x2c2c20819837f014cf,0x93fba157e560f427b9,0xc005309e240200565c,0x97166af54964232c05,0x2b2b4493fe7be1ec85,0xa0014cb898490b0100,0xb6a55f44afc1ed3301,0xdf014c52e834d3ecf2,0xac26b14a13e0561619,0x1a02b8ab014c4ee9dd,0x32994e2ca9b1707b80,0x2c4827393a972913e4,0x253977a32014cc8122,0x3f09560f7802004c13,0xf819cb84913e85568,0xb079cdc1c3fa9fe936,0x14c55a83812efdab,0x4fb0b2e2b09962b0b1,0x29c060005314cac6a8,0x14c3a996edc27339,0x298030168cae259010,0x960f88029990dd6d60,0x56a613a700807be275,0x1942c1f2338f5f4592,0x2c5161ad690100d5d9,0xcf8d12553ac8684fc0,0x50174f4760c05d0952,0xc80d8178b395834f3c,0x6c33967362c9eb3eff,0x1ea958806c336bfc80,0xff65e8cac02104696a,0x8ade780da7b562876c,0x32563924873ec1c6af,0xe6f59e02316f006e58,0x3202304035068e6]) (by decide+kernel)
def stopd9_11:=stops 40 [0xf2fc43d617e4843cbf,0xc843cbf10fa45fb610,0xe5f887bc2fc43d117e,0x64c917e21f10bf6021,0xe92b05fee1fc96e2fc,0x7f24b0bbb03f92b05,0xdd0fee8916ee8917eb,0xdc905c97e9d63fba1d,0xf9f98fe1723b920b92,0x3f92bc5fa7c8fe4ce3,0xf4234917611a48bfbc,0xa48bd09d245f846922,0xc17e4a917ed8917e13,0xc8917e4bc17a4b]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 547 2446 [0x4a252894cda4324f6,0x540582525493da3cd8,0xac512552aeb62c92e9,0x94d02558cde2b6b198,0xbf83f8a67521577f2a,0x8d0068d028053006a1,0x203502e580b877ca39,0x6398d573df0170c982,0xac9a4ca7be0341bfa4,0x157a2500a674406a3c,0x5ea5e2b00d04a03509,0x5364e023860ca24d25,0xab2b00a610498324e6,0xc7f37b6a0301193c53,0xd413b06f18c8a4da45,0x98991bcbb032423282,0x2dcb27ccb602dc5616,0xd88fa0b544c324ea50,0xea878c58325790140c,0xcd6587a37d1bb03ec4,0x1e3005c805c0402804,0x131480531352862400,0x6d5b6739ce6c7124b5,0x83b107871e025160f3,0xb18642aa02d003091f,0x2433d5c94952859612,0x6b8a80b047e0c12501,0x31e41db7602c07fca0,0x584d1253a43cab2ce7,0x47312092bea510140b,0xb18cbc6636c93c80ac,0x5a558a15af59d5a970,0x560b520ede739771e,0x890208060738058e64,0xb29b5a2f1701427f01,0x8e51a4a4240560bfa4,0x9079b78b39c8e7391d,0x4c7f9d919d46569947,0xce21ad4bb2589b61a6,0x85616b89c54ca48463,0x64119663d9a4cfa101,0x9fe06241020201ce81,0xd4a995836e926fcb50,0x1d0ac528cbc030869,0xb242f46ad83746824,0x44b2140160d6a73ea5,0x5a004a254cac19007,0x1ee4e73d0a02511978,0xca4d9a0b60a29ac977,0x4a3363a68b21e45825,0xc0b280caa25e8f0c0,0x6a81abeaba6a140012,0xb673937e804a151a76,0x3be9b064a974ac4db2,0xb32ce2602727352a5d,0x1f2dbc094fa651e41d,0xba490c803a1fa7cf13,0x49ff4d2f533532947b,0xe3f3b54a3ca3f3bb4f,0x2269cfc7eb659f0ca3,0xb30d894f90a196736,0x4ac598f25403a25a65,0x153e29dfca7a6f2559,0x555a5bc348b6543]) (by decide+kernel)
def stopd9_12:=stops 40 [0x2550bf6848bf2488bf,0x24f0bb0c48bb0c48bf,0x22fc906a97e4856cbf,0x5f88245f92885f86b9,0x5780245780245f92e4,0xf4236c1765ce3f929c,0x917e11a13a5f846ac2,0x1a1a25f846b42fc236,0x5f846b02fc235e17e1,0xc91fc235d8cbf08dec,0xcaf2771fc2349dcbf3,0xbc2cc6f0b31fc2342c,0x1b12fdd9c7f08d7652,0x34bfcb91fc6c47f08d,0x11a5f846c42fc35c2,1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_12:stopL9 stopd9_12:=stopg9 (stoph 448 2592 [0x41669c53df1406108d,0x128b69f04b9bc34bf5,0x12619204c709339360,0x44859c724b8501682b,0xc6dd91a4328fceed1c,0x6796764025059ce34a,0x8f426a5101c2e16c81,0x9249c4b44e63809d09,0x1e739ce43d8fb9548b,0x16d016800239d92ac6,0x8f8c80a45ea5102056,0x78074684f84d89d917,0x2cb60f8eda750160b4,0x176fc01d01bb28ff06,0xdb37e45d3b03342749,0x2bfcb60515a3c40902,0xac3d7f00e8d89f890f,0x3a08a4da432b007426,0x9c4536f3f1fe764ec0,0x52a1ba8eea50b7023e,0x96f45341241c7813e6,0x80743473f918f8099c,0x423e89ba7141406701,0x410121010280b740b4,0x9466c4aceea3feaa1,0xc780b0113402d046d0,0xd84dc4e24ef4fa4ff4,0x4bf4c54d0480946731,0x9149f4b6491b448d3d,0x82569c0250187112f8,0xa004a25102c0b780b4,0x62c7aa02511e64f805,0xea22af46ae7d832295,0x379f76365a87ec9a49,0x7fd80690321651ab62,0xea883d47b3ab723ff2,0xc8a0a20f20328402c0,0x8ff0c805a0b2030860,0x8ca3cb7cf895b372b7,0x170851aa56f78952c9,0x8b3f616a994df4bbd6,0x543c07109237126ead,0x1f44351ea41ab48746,0x56542e20071085967d,0xea480e229757756e34,0x9649849349a49b49d4,0x880bcded954b39c924,0x92e2164518fcad83c0,0x15959a0b8c28914aa4,0xe5d806905aa0349295,0xec4dcaa2492400d1e8,0xa4255bc7e56c034842,0x916dd5f6a553e56301,0x238b7e8a349465628]) (by decide+kernel)
def stopd9_13:=stops 40 [0xd2bc004697e11bc8bf,0xfcf7c7f08d9c578008,0x1fc9c6c17e11a3f921,0x3fe5dd82fd3d47f271,0x7f2371fc8dec17e9ee,0x7e5c23f970d82fd3ec,0x7eb2c17ab2c176b2c1,0xec522fdb582fc276c1,0xd1582fd9582ffc582f,0x68d82fea582fda582f,0x8785dd8785f86b05d8,0x7b05ff6b05fb0b05fd,0xc8bf1160bfb110bf0d,0x160af0160bfb1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_13:stopL9 stopd9_13:=stopg9 (stoph 417 2679 [0xa34df4e5692f0b8ede,0x3788950c2b71966e4b,0x1c0f1472a485c814f8,0x1604c94e9d69da92a,0x8f4492634e901684c9,0x45854505448712a20d,0xa14160348546854605,0x729480d2151c375552,0x8d50ec0349e8c05a03,0x7ed58a0780a8d4935e,0x8981925832a402a3c9,0x42bc180944a05b8172,0x32d2a5db8f5404a232,0xb00d2372f46ad804a0,0x922de2a440b982fea3,0xc54a054981d9524a8a,0x2c37f14f454558a951,0xda654c854c054b9195,0xf0762feade8f2a6814,0xa9c3dcb14a9b006123,0xa4aa305ce0aad80610,0xa1aa34030924d153a5,0xa9f15dbc1e3b153c0,0xc5511ec0610aa10aa0,0xaa602d055191f804a2,0x2a5417416700b47b97,0xa50501680e48a2a90b,0x16c553054f9e371d8a,0x55416e6901682a9c0f,0xaaa03b704aa554818a,0x3b15560b56a85175fc,0x92ab155807fb3ff6a4,0xd4aad2deca9223d30c,0xafa3b26a955c614fa3,0xb1fad95602b0e5579,0x2ac8b153247e949562,0x132ad42ad001842acc,0x1fc062aa62a780c061,0xb42723d156c185ef8,0x55c055b96d6552818,0xf495721b15c07f8025,0xa855705e32d6ac5fd1,0xa60bfa3655c1eaa55,0x55e855e055d855d1ec,0x80157e5834292af836,0x5982e9230c0472ca95,0x2b0cb6ad8ac20ac13,0xacaa123f58501a42b1,0x63d878be6f6d4ac52d,0xa73d952658ac723cac,0x927b2ae82b20b26aca,0x157647eb7afa3b15,0xa9c0a9f0aca2de702,0xdc8d537d18aa20061,0x8080309ecac603cabc,0x450901283028a8f1c0,0xc0acb0a9a0a952301a,0x2ea005a0ace0acd0ac,0xab02aac5093028acf0,0x42b402b042af42ac42,0x1842b2]) (by decide+kernel)
def stopd9_14:=stops 40 [0xd617c196b0bfb138af,0xb0be70b0bf0cb1f832,0x8deac2fdc0fce07f70,0x353585fa768fe37a3f,0xfd8047f2ed1fcfb47f,0x275617e17a3f85eac2,0x585eaca45f84eac2f4,0xb65f86585fb4585ff8,0xc35d617eb0354bf582,0xd6722fc42c2fd6442f,0xd64e2bc02c2bc02c2f,0x23fa788ff487f2d91f,0xfb60f32fdb04e96e41,0x1b16797e1e63]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_14:stopL9 stopd9_14:=stopg9 (stoph 551 258 [0x5432a40711b29e8a0a,0x2aa1eb0bac2a2bcae3,0x815a25952b082af856,0x24b80bc42b48372824,0xa95aa15a815a62b4ab,0x15ae15ac0609285688,0xada0ad9250bc42b607,0xa56e960f3cadc0adb0,0x2b842b80715be15bc2,0x982b942b902b8c2b88,0x57380221295a22b62b,0x740497817904958ad2,0x575057481e795a22a5,0x15d84a179057580220,0x6cf041454aee0595da,0xe015de10681be8dd87,0x20a15e20088125a15,0x4d00a0a062428a820c,0x7b80785070907021d8,0x40931093008b008350,0xbcc55d95e458992004,0xec15ea15e84b601102,0xa062428a820c15ee15,0x5f415f215f004d00a0,0x815fc15fa15f815f61,0x6021600155015fe008,0xc160a1608160616041,0x61416121610160e160,0xae90ad61d961816161,0x2c34d42ec0ff549ba0,0xaa55504dd0ec9322de,0xb0f0b0e35b0653007f,0xb120b1133d52c403fc,0x553926616261ffe0c,0x3fc3f15d43b2b5c2c5,0x58b9e0cb160b1533d5,0xb5649a041b12963046,0x324d496c41a0a96320,0x52c701658d858d1e8c,0x55547e0cb1e0b1d33d,0x758573856c056912aa,0x2ed2524ac0bcc55c5,0x216405892d0b1f0486,0xf0c0e160cb40a0e164,0x1fe1aa5551162106e0,0x5459181964416340bf,0x94a8160015e415ba15,0xd1d95b62a4dd817702,0xc948f26ec3fcb240ae,0x42b783fdd94a45a52,0xc2c98292a3ca60152c,0x6f8e3fcb2835cb62c9,0xb03d61334581057985,0xb03270c2c0c7760bbc,0x2ca42ca0b659186ca3,0x5a16581656165467d5,0xb042c5120597055516,0x1fa960a5804a033fc,0xa8b292bca960c4a570,0x636160e15c23bf1494,0x65e47961015e815c41,0x870b302c17a05870a9,0x7659501ab2cc429287,0xc242b8c77e3fd52cc8,0x662a585057a85720e2,0xf50b1c1b9632163416,0xd1522c820e03480a02,0xd015ca38adc0ad503b,0x14a2161615ec15dc15,0x10059fe02504de04cd,0xb360b350b340b140b,0x300bd80bc02aa8b37,0x1c38196c1430121c1,0x94426f02ce42ce01e2,0x52cc82cb82ab02aac2,0x61815ee15cc38aaa55,0x3fe50bdc54aaa8fc19,0x6f64f860b50adbc5e3,0xc3e24405c12f012e23,0xc1692de2c942838b6d,0x4427402834b1954c38,0xcb3b236e59d05d527,0xac2f8236e4f3059e16,0x415605632ab415584e,0x9c16d552cf42ce8197,0x1152d00ce59f859f04,0xa0841c86f583d73c14,0x5042d0cce49c85a105,0x2aec93b065f055a150,0x90168e168c168a1688,0x6169402a66aa969216,0x169c169a1698169]) (by decide+kernel)
def stopd9_15:=stops 40 [0xcd8b76cd0bf6d48b7,0x91fdb1a497ed856cb7,0x5f9398fed89ccbf34,0xbf6dd8bf6c1ee5fb66,0xedb916ed8416ed8354,0xdb04d97e7de3f9778f,0xbc0362ff2f47f09b1f,0xe5fd22fdb4e2bc0362,0xdd22fc81c7f207a45f,0xb1fc82e917e4f63f93,0xe4f23f9fa8fed87f20,0x8b7d43feaa45fa6f8f,0x8bf4548bf6548bff14,0xa948bf694]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_15:stopL9 stopd9_15:=stopg9 (stoph 416 2895 [0x83d814b8528c5192be,0x4156cd42fb3d1bb63a,0x6519474a0d4295e1b4,0x5982fc0bc51e72b5d0,0x5fa4bb47e8f771cb0d,0xcbb71f6561ba2b07a8,0xd5b4b0fd1eb95cabc1,0xf32f3efcac5549c5e0,0xb961ab6d4a5906dfce,0xb2b7a3d63ccb20e3f3,0x18cc00abe091205fc4,0x4596e6d21ea8892a53,0x4ea17f91fb2b1c8a13,0x1c5b56cce8caec55a6,0x3bc195952717a5cc6c,0x4eb1cd12b8c2b35a31,0x48a03000bd1a44b2,0x39acda3aa28c661056,0xa9447e360d1255b06b,0x6ea73249a3f0656572,0x7224ae45bd8959e51b,0x561048b03012338cc,0x121eb0e6497498c662,0xd0945e90a53255a72b,0x5588f4739209569389,0x93c7d21fa373749a35,0xeda86ada3f1bd6d416,0x2b6147f45a0d2ffe8,0xb9762e3fa3091802b8,0x4d52ac6b9d59aa43f6,0xc08f58ffd722dd90fc,0xc7f9b751c8d4560f50,0xb7ac1fa3b02a66aae7,0x9f1724d1954c9c1b72,0x5a7d5bda85183033c5,0x38838b2b78326f2c93,0x44fa3f18ba61c656f1,0x2340c1027727516b1c,0x31b4c1990158c13581,0x946ae2ad62b362952a,0xb12ce4329293a6987a,0xaa3c98fd992a967c5,0x264d2dfc33282b20ad,0x34f62a148de6e2abe3,0x296a5e38fc33316d46,0]) (by decide+kernel)
def stopd9_16:=stops 40 [0xa917e1ef48bf6148bf,0x22bc0522fc356917fd,0x1c7f49f1fa94e2bc05,0x2311ec8c47f0c71f83,0xdc51c6f0ff1ec3fc7f,0xbf22f1fd9422fc3782,0x76d1fd91f997ec9cdc,0x9de3f9aa8fec93dcbf,0x482fd9222bd91fa97e,0xed1917e29a3fc81fd9,0xec1915ec9e17e19917,0x9442bd906a97fd9917,0x8a22fc0322bd9722fd,0x60445f96]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_16:stopL9 stopd9_16:=stopg9 (stoph 572 2982 [0xb7773156552197adbb,0xb6ec8598eb60fc41c5,0x1fc56d5dd463cf865e,0x25b9c499497a34c5c6,0xbbceb68ae7e8d518cc,0xa3509702da7bc7148b,0xce6d24fa511a46970a,0x826b824701829b1329,0xa67ab236a033382b3,0x1aa4af4ba3f670250,0xdbab667eb3c532a183,0x16e236f60f3c16e158,0x15a01360123c5416f0,0x8da66299ea1b5819a4,0xd46df39123c5416f0,0x699fab121482d3374d,0xca861246dd57a0d566,0xa0ac193334cfd46de,0x565636e33502b489c3,0xb712405430b321920d,0xdc491150c3028a1351,0x4636b833582b5826c8,0x3b04510fd1a114d1d,0xf636c02b601f561868,0x2c97256908a67a9a3a,0x84f7f572dcbd2c927a,0xbd52071c08bf432019,0xfa2c66d066c056e1be,0x7fd50cb08a0cc8aa79,0xf458cdc6ff2ca3f076,0x2fd27ff7fccb29f695,0xf8b96619bc54844502,0x76a9b90a030969425b,0xa0c242c956af46ad95,0x2947e0f39ea8aa9932,0xea26ac5aaa42d5d115,0xa3a5b849c4de5d836f,0xe00ade0332165baaa9,0x228704a45aa368b8c,0xa65606400aa02e0312,0x78907180671057025,0x8ec18407a0805c0065,0x2ca4406525aa03405e,0x4b01708fc195950170,0x6590170f458ce40ae2,0x40b60668f6a2a80b82,0x8aa4dfd2d335bf90ae,0x805c0b2dc0760591b8,0x22b996066ccabe2dfc,0x864492030e142419c0,0xb2e554756db8ce60ae,0x9cf448a45b2f54cad2,0x2a18a5bf833a165e25,0x10a2f2adb7f186c389,0x81220955b9466b033c,0xdcb624981878e120cf,0xaa2cd542eb1a19d015,0x1a00231abe189c49f4,0x20374b81a102dfc2b8,0xe340cea0af0092806,0x5a62983e9b80b80f14,0x6901a0579255256a56,0xf55bac73712e92ccb3,0x8cf277c97f1cd33ffd,0xc8446025db92bf0e8b,0x3105f2cabdf2172aaa,0xd7f19e0013c26f5640,0xaebea013c541990245,0x8bafe33d833d02bc84,0xb155d794af9741f32,1]) (by decide+kernel)
def stopd9_17:=stops 40 [0xf2e91fcba5117f807f,0x91445f8968fe25a88b,0xfe8445ffa1fc6447f1,0xbf0c88bf6888bfd03,0x7e88354bfec88bf44f,0x7ed2017e01115e8b91,0x2763fb413b2fddbda1,0x85fb44f92fda1f497e,0xfb44fb2fc8cc7f2336,0xf0b42fc6347f6831a5,0x482fda26f97e7c23f9,0xa13e1d63fb40eb2fda,0xa17ed1e17e19a17ed2,0x1a442fda07b97ec1]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_17:stopL9 stopd9_17:=stopg9 (stoph 573 3091 [0x9788bf9b1065df7fd5,0xb477d5c80c458b44ff,0x6c2f8cfa0cf80af409,0x80622c5a1e341e301c,0x7fcb3dd25f596957ee,0x7433c1df14354ba739,0x2f4603084ac50d5b7b,0x9a91550ec6526907fb,0xea943120ac1fbd45df,0xe824554a3f595b42bd,0xa5bab6cea4c401d04a,0xbe0ab78b50c4cf82a8,0x6a2f3f60e925bbbb4e,0xa2b01a08fc19595271,0x683e2a2ebf8cfc0af,0xefdb94ad44b90253a4,0x28849503140a9a7e1a,0xe071d067f057e336b7,0x5b0901a0f928065078,0xb2540650bd18bb06ad,0x7b401fc3297100d02,0xec61262eada4fcd5df,0x215fc289b255bfb236,0x2aa45e5576f57cf5df,0x2efaa5e201a02cb716,0xa7eda16000cda5024d,0x152b7dd45df15520cf,0xf5ed124d6c5977c61c,0x87b47dd42a149a3f7d,0x75294d374096097384,0x2034068d154984b8d4,0x9603153624d202e19d,0xc78390034002c18ac4,0x737a8967424880d023,0xe01dd09c11497f9653,0x16342034182c20ac1d,0x95fe47fce594ed1e44,0x393017458baff172d5,0xf83bc03ba103bc03ba,0xeabc2e3b2b0c05d1d7,0x4b8e0740073c01742f,0xd2cbfaa1e481a14562,0xc34446d3203299bfd,0x97adc51d3faa73698d,0xaa3c80b45ada64e70b,0x841d862e22094c3296,0x3e8c9501a48f2ac032,0xbba01280d3160348df,0x9c434e61362cb8adad,0xac31623f00b05b39e1,0x3d1b8b5349216d7d4a,0xa34ec1db8ede2d4317,0x3d0aa71f86872d33e,0x9a4e2552711540328,0x3622158019422e8858,0xbc2e3b2b0c06500683,0x2600c6001a0017023a,0xf260e440d100b0c2b1,0x8d2b01a00194216408,0x5c689058715a71aa44,0x90e241ee0fa45571aa,0x40c023886db0588031,0x65328fcae221dad90b,0xde54a54d1f494a179b,0x9c590194ce65c79ca6,0x1a448b12581ef23cf8,0x6f90c85b2d93ac0f80,0x1d9c30315f8f25255b,0xf9c3b002eb07c4a8c6,0x34516cbd41f22a2adb,0xca14b5a8642e0]) (by decide+kernel)
def stopd9_18:=stops 40 [0xf30ff9aa17ee7350bf,0xf6a17e7f23f9fcd42f,0x18fe7c750bf1fd1fc7,0x1e17e1aa17e45a3f9f,0x42fea07b97ec2a17f5,0xc11fddcc7f2b51fea4,0xf11fc306896ef07fc,0xfa19717ab87f0cb8bf,0x6485ea41fc3242fd70,0xf0cc0bf0cf0b7483e8,0xf0dc8b70c20b70dd8b,0x652be60df307f0d30a,0x18517e9fa3f861]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_18:stopL9 stopd9_18:=stopg9 (stoph 647 1679 [0xacb9393faa7377fb95,0x1576b322454bc66440,0x15dff9cc8c0c8b0c8a,0xd52ebf8c7bcc8e0c8d,0xbfd52ebfe502a72bbf,0x32400cc8f1d7faa2e7,0xa1e324cce649064896,0x2e192c2a42f064a864,0xe4a6503a6da9d7f99,0x72144610be0f2c0f2a,0x193419321930174a15,0x5c286a991419381936,0x602d064e8ac50d5b2c,0xaad8c8b13fb3278f4,0x4650960e33280327c7,0x466511e0ec02512ef3,0xb66461a99460aa8094,0xdb8ede3290d778a8d5,0xe920552eca90bc06c1,0x528280b87a3b0602e1,0x465bb19301b2e65306,0x8102a8fd329c57d199,0xa65586550a995238ca,0xc99358a6568ef19582,0x70a99345901a0cc9d0,0x8600caf1c652828665,0x6c5711b560d58ccb00,0x853270d4bf9baa64d8,0x22bbb56a190c2194c7,0x50d5ba56eb51b7b196,0x960e3b19646aa86fd5,0x1b70ccb42dbb526659,0x93cc2ae855bcdc3327,0xe40fc0239657b9d461,0xcaad1996a066599626,0xe703e4ad04311e8d5d,0x5b065406cc6f0c370b,0xc65d065c865c065b86,0xa2d0c71158fc4e196e,0xbc0d98ea1976177e58,0xccc00cbf0cbe0cbd0c,0xbdb72a4ccc20cc123,0x7886423e84adbe8cc3,0xce789da23cb86992b6,0x39066205f409977c13,0xb520b292c4e0866286,0x1c05f4899780177c78,0x1c3318b0a654863b06,0xb0bbf3c51696332033,0x288fb66ccc90a600cb,0x333833343330332c33,0xe6691633443340333c,0xb2909c1095c08653d1,0x50cd40cd30bc009db0,0xcd90cd80cd70cd60cd,0xc30cdc0bd8cdb0cda0,0x8517066e84e81e8c9,0x6f028b3663b865d85e,0x21599c219c02a66f86,0x33943390cf54ce30ce,0xa797fb6dd46731e0e3,0xc1e3fca2f0a251592b,0x8ce90ce80ce7158a63,0x32ec2f04f145c19d45,0x19d81fe67586fd2744,0xe219e019de19dc19da,0x50cf40cf32ca99e419,0x7ff8a2f0a250bb80cf,0xc067b84af0433067b0,0x67e067d867d067c867,0x2c67f918667f067e8,0xb6fe33dc335cb6ecd0,0x1a061a041a02370c39,0x7c066c16dd9a0800c0,0xb46838683068281c66,0x5196c0dba1f9541d6d,0xa82ae828c02898f649,0x610cca0cbc0d08232c,0xccf90cec0ce70cde0a,0xa161a141a0a1a1206d,0xd17db2bd19a1a1a181,0xec28c47665b836f07d,0xf14645a333e833a02a,0xb4337c332c32f42f08,0x1b9a1657ed9b31e433,0xae8d110d100d0f0d0e,0x4af843396f10c41bdd,0xc390bea152fa096be,0x1e01d8b1a023714c7a,0xd0556daa8d132be689,0xc289caf92c01a2879b,0x2a831ec345834542ca,0x1d8345c341834043,0xe068d9e34683464346,0xa666065f0dca332c68,0x28966f6cd98f819dc2,0x6c68f868f068e8dfc0,0x68d9e3488348434805,0x414d98fa1a481a4646,0x32fc2e6389e28d0349,0x2331f833bc33803334,0x260d1d0d0f0d0e0d0c,13]) (by decide+kernel)
def stopd9_19:=stops 40 [0xb27c50be287f0c289f,0x15e00317f9863f861b,0xfdc45e17e1a715e003,0xd3de17e1563f855bc2,0xa68fe69af0bf34f1fc,0x7f4d31fcb8c7f0c3f9,0x6e32a3f8cabc2fdc4c,0x785f86abc2fc56de1,0xe2e3fbc9c578078578,0x58d817e7ca3fb8c8fe,0xd817e1463fb00a32fc,0x8fec08d4bf1d31fc74,0x3f98605b98605f91a,0x60773]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_19:stopL9 stopd9_19:=stopg9 (stoph 667 2613 [0x3002e6cd270bc33c56,0xd0c2333c0338433383,0x3032b0d1e0d100d280,0x4af39b46949636e841,0x69505aa05961b18cd,0xf17d61a581a562a639,0x1c340832ac31fc30e8,0x8c8689069706969634,0x4c834c434c06e69786,0xf4620a160cb034cc3,0xa165a645cca34d434d,0xa701a6e1a6c178816a,0x41a0e187617d81a721,0xa7a1a781a761a061a7,0x1982788d3f2d19a7c1,0x3e1a2219e219c4199e,0xf8d420d410d4015b1a,0x6680cb434fc8cd431b,0x28a3510778cb8357a1,0x188cabc0837328d452,0xa5f002ccfb15336433,0x8d871987817da1a8c7,0x8080ec37f1a081a8e5,0x494344c35200068344,0x59b0415032e0d31233,0x6a483018e32e4d5e8,0x588cb2e0abd0b626a5,0x33683340331c33082d,0xc833a4338c2a682994,0x35343530352c33f033,0x443540353c34003538,0x3434354c3400354835,0x583464355434383550,0x356835643560355c35,0xe1e6fe34c83498356c,0x57a167037e865e466a,0x19904655f041b8cba3,0x4c43c699867e8a99b6,0xcd5e0d5d004703330,0x23c19a01808e6aafd6,0x156011c0cd5f15d433,0xd7a358073683fd1e8,0x9c0417033603350d61,0x5afb4e651be011c0c4,0x800c3e0bee09ea35ab,0x8d640d630d620cad0c,0xa9aca1014199fc534f,0x9eb47e0d5d7eec6b30,0x5a433f80f35a06e6b3,0xb066410141f9535a83,0xbef3d1d83f6ad335ac,0x8b866b6864106b60ac,0xec9b1ade1adc7b165f,0x68d85300ae84e94c7e,0x35c454d702de34fc6e,0x95866e1ae457c07603,0x701ae617e01ab4e5d1,0xae806a97de5bce6d06,0x35dc54d762de35d471,0x7a333fc32b0ce48c3,0x7ecd792c6bd06741af,0xe80667f86bd0a99044,0x52c19afa1af81af61a,0x3c6b10ed638cd690cb,0x66ba8dcd730d740d7e,0x6e551b1550b401af84,0x49ac6384c70335fcd,0x680119adc16281ad45,0xc06c186c106c086c00,0x6af42d0819d86be86b,0xc1b0a1a00158211b08,0xd6f153590747ef1b0,0x2c561018b441aac33c,0x6822a1a011b75433f,0xb067e261ab1b7b1b0e,0x7038e510640d083620,0x1a3166e5ab96b6dcb5,0xbf10d89039a74e5506,0xc05a50d8b0d8a00430,0x341a401d9398d8d0d8,0x63c3638565f9068d39,0x91154e1a281c336403,0x386a500867a30e1d8d,0x6c0d240d1c36484e03,0x146950086183127810,0x20c010cf64ed00ce1a,0x8198d932532bc019c3,0x2e86ca86ca003085f9,0x667d39156365832a5,0x2cd970a783cac6ac5b,0x1b3217e807654c6cc0,0xa30cd9b2c1a2899b34,0x3a8c99b38190a00c27,0x76dd9b3a7b14061033,0x1a02370cd9e03d7db8,0x941b4200c01b401b3e,0x38f46363836280d386,0xb97ea0a6cc86ca066d,0x50da40da30da2005f1,0x4b86961b4e78da60da,0xbe66538d5636a0f37d,0x90c17ec2a6d49e6eee,0x6a8346c01d8f6aded9,0x3b2034c0dac2336ac3,0x3a5a168c0c49f041c0,0x74e2d00ec1b5c78dad,0x8561852d84e500be19,0x58064385fb86d806d7,0x30db20d170db1036e6,0x1b6a78db40db]) (by decide+kernel)
def stopd9_20:=stops 40 [0x1ee578588eec02c4b7,0x63fb01132fc20c7f60,0xf86bb02bd806a97e22,0xfef063f806057b0e45,0xe3fa6a8fe55e3f9538,0xcaf0f7e45f9588fe2a,0x612b2fdc77b17e003d,0x931fde4fb17e2563ff,0xec5fa728ffd9394bf7,0x549f71f1fcf9c7f3e7,0x8fe23b13fda217fd83,0xfa6b8fe9ae1aa5fe62,0x1aa5f89c8fe2721aa5,0xe6961aa5fa6c8fe9b2,0x1a58f]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_20:stopL9 stopd9_20:=stopg9 (stoph 469 845 [0xd8f0d8b034e56b537,0xf80d9a0d9509700876,0x1d98519b6e1b6c57cb,0x8d2c0b4806250020e8,0x15db6e1d8ac40a5c1b,0x8772536e4b069c8db8,0xd9e2fe414dba15bbe8,0xd101d9c600fcafc66d,0x5980e6de06dc06db06,0x7d1b7c2a64286de962,0xac83b5a8dbf03fabf7,0x5fd12c3fbbc288780c,0x700bc2abe19b705af4,0xd6ca30e6d89ada1563,0xb0d012be6e106e08dc,0x42157fd6ddd8d9e0d1,0x64c364071b1a099809,0xf300e64371a5c169c3,0x9f22f2a370c204008,0xe10ba70b190d9d0d98,0xdac0da70da10dc40b,0x5af2a8cdb70d730db5,0x66e68206e006de1705,0x62876bca826e306e29,0xb637200d50543371c9,0xb8dc93c1ab7a512e24,0x6aa266e5960cdca05,0xdcc23f064b912883c,0xb9c06ac1b9a4b1403a,0xd11c6e801aa6e796f1,0xf0ef2a8fc6e90ad8d,0x4dd32c186ae5c152f5,0xfcb47eb828537505,0xe182016c1f8dd52e0a,0x6853e06e5054e06e38,0xa0ee0a349437446e6e,0xcba803ac3580dd52f2,0xc0186b837375c37580,0x61af0e4e6ec802106e,0x8438dda154e1ad818,0x802106ed843d1e8cd8,0x286251821001af81ae,0x62005fd81e45f043d9,0xd8ddd0daa6ee17c506,0xde3cac61e2dae9a0f5,0x77cb06b606add34dcd,0xf8a3780565fe1e8c33,0xdb762df14190f86b4e,0x6c01a0e1bc41bc2071,0x2a6f211dbb78de30b8,0xe160c87a0d3f1b9bca,0xb2cb0d84b82bd1aa5f,0xedbb163b5c1401f818,0x3b61b1118777e00fc0,0x341c00fc2d949479a2,0x3652c68296378434fc,0x4bd43f72d10fc7a354,0x36615d43c04a2d72d,0xb0be0cffbea8bd8de6,0xd05836503e3379cd55,0x11e21101b3899bd21b,0xbd447aa025043f83ce,0xfd2337b437b0f1bd61,0x5ff09c7d804a0dee0b,0x4168cdef2c02506210,0x5b46a9be25bc6f801b,0x1be45887e0c1b481d,0xc54bfd15de556cd110,0x955b345ff92c3fb37c,0x17955bc1ebf7]) (by decide+kernel)
def stopd9_21:=stops 40 [0x98e3f9598fe1ab10bf,0xf9148feebe3fbc08ff,0x3f8978fe02215e1c63,0x58f61163f8d98fe2e2,0x104785f8f617e3f84,0x4bf26d005f802c5f8,0xbf002025f8408fe002,0x517ea07f5000bf0120,0x832fc07a2fd50fe01,0x62fc3bc7f0ef005f80,0xbf002ae5fc61fc04,0x162bc007197fd07fe8,0xaf0010257936802bc0,0x404]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_21:stopL9 stopd9_21:=stopg9 (stoph 641 3567 [0x37be83217ee5f9bdb5,0xdac8c3b1be82be8e,0xae48be3094827fd0db,0x66fb16f071d8df50ca,0xe7bb3ab2d4f8caa61c,0x8a9bf05bc6a546a9be,0x170c4eac36d236e6fc,0x337ec54dfa2decaa83,0x7ba8522043170db88c,0xf133f54c14e6e3b081,0x26e025281b7919955,0xc081102371834c02e2,0x837f4836b29aeca8df,0x3800543720dff2337f,0xdd00dcc8dbd833804,0x515afebb1a129c1090,0x5638088c69a05c5037,0xe3380cb06e42619cf,0x4250376136f43d476,0x1e86e5069b05c604dd,0x7021435475f575d56a,0x3160ddc2c28e051baa,0x381c3818a169bc621,0xc142a704960cb5a382,0x9c05c713ab0de08db9,0xe0b0339ab27adb286,0x90e6a8ce0e0e0d0e0c,0xd0dc4a8042703b6037,0x26f0254821401db81b,0xf3a46373034e82e48,0x6d1c241c221c201c1e,0x9941d57b59356d55d,0xe1c5470b070a870a07,0xae1c341c321c301c2,0xa1de3874387009c360,0x1a801a7c1728afb406,0x1ffc387870f3e0b,0xc401c3e045ba029812,0xb07110710855d00a61,0x1e1c02980200711800,0xf870409e007e08820e,0x220c389020001ffc01,0x1ffc023422fc2210,0x80ce25150df4011820,0xc00fc011a785c76005,0x341e801a840058706f,0xa6b2808d05cb01f802,0xc4e1c4c38dfc1624aa,0x29802301f1c521c501,0xb0e2a05ba712035100,0x6a2380d41b9406a0e2,0xca423471600340a840,0x110a1c541c3e06fe00,0x7b69538b071c5a1180,0x380155407f007a1aba,0x717044305c6a305cb0,0x8d5d950c57b2807f2c,0x8a1538bc700fe795,0x8715871012c381007a,0xf5d1c6042344608443,0xc38c8b1c6206fa3534,0x7600580c05c211a38c,0x1c10980f40114785c,0x9c835202e6000b0215,0x2289603d004503d083,0x7f45692a6807a1aaa0,0x542032802e071a0e3,0x4671b1e0ca71a8e38c,0x7e04338dc01e401c8b,0x8dc71c7011101c4200,0x12c010206652a9363,0xc08100963825538e4b,0x3c0e3b0e3a1c0409e8,0x121a71112c0801bd8e,0x6612a5271e81918411,0x3c7200a9c7e1c7c678,0x1144aac38300800051,0x204c802885453d5429,0x793d9c7a582601800c,0xc821186111618e2300,0x18183841b9bfc7a371,0xc863d342c763908f11,0x423f04cde30b7b06a9,0x8c070c0407e0e450e4,0x1c921c9008561c8e1c,0x980d4a1c961c9409be,0x1c9e1c9c006e1c9a1c,0x420703940011870f44,0xaac1738138c10bc0e3,0x4391039441e981ab01,0xaadeb20ada2baba391,0x3950394c39488fea74,0xe570e5635a4a6a3954,0xc0e5b0e5a0e590e580,0xba1ca2380530e0f0e5,0xe8ce600e5f359cbc1c,0x2004f003f070807308,0x73101c500230722872,0x407320270873182168,0x870f481ccc46732835,0xe9c1ab400580e3801f,0xcd04b399c391439101,0x607358735052d1cd21,0x6e1c04687088736873,0xe720e710e700e6f0e,0x822a401188ce740e73,0xa73aadabaaa399c1ab,0xc073b873b073a818fa,0x350709073]) (by decide+kernel)
def stopd9_22:=stops 10 [0xa8af5000af0120af,0xc015e0020caf01e8af,0x57801572bc0462bc3b,0x1c657f400]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl9_22:stopL9 stopd9_22:=stopg9 (stoph 355 902 [0xcf04ae038f0e791c41,0x8caa87a8073b06af05,0xacb0e7b0a4630ca39e,0x39f82eb039f48ce7c0,0x4b2f98caa8e7f31ea,0xcfc1cf41d041d021d0,0xc1d0a1d081d061a961,0x722072000ca1c261d0,0x80d600ba0095e08600,0xcd01ca61ca40f520e7,0x10b471d101d0e1cea1,0x820e810e80307a3a24,0x3a2cc7a8e8b0e8a0e,0xa342cd82a243a30353,0xc328e140e8e0b7e233,0xd2038e8f038a153a28,0x9052419551cf41d221,0x5c1d28467498566874,0x60724619583d1d1417,0xba2002c09600862072,0xc1ca80f540e7a0d620,0x60e950e8a0e7a259ce,0xe990e980e970d4d0e9,0x6c10acbf28e150e9a0,0xf4745874e874e0e3a,0x19d3e151a1d3c16686,0x42655473f05c007501,0x625881ca061a98f51d,0x11eac1cf81ac817485,0xa8745873f0734872a8,0x2a2a70b06a7074b074,0xa8c71d4409be096407,0x9f95f1acc174c3a903,0xc9a8e6a0e56023d603,0xc82cd03a983a942918,0x306a3a9c3a5c3a0c2e,0x800eab0eaa0ea90ea8,0xeae314a3ab48ceac0d,0x75795f353c3700c9a8,0xce1702756875387580,0x3540e3ac4395c0e580,0x807598566854487590,0x75a0758075786c286a,0x31782d1d6a629475a8,0x6ac168e180eb60d562,0x3adc1384bc28eb430,0xe075d875d075c8e3ae,0x59b075f0524075e875,0x8000a264d4753875f8,0xe60d582d1d681b041d,0x6b405d4158966072,0xe6b0e590e5807ad074,0x20d510e980e840e770,0x160eb40ea70d860d5,0xce1900510ec20ec10,0x8762056587618e1a94,0x311e0b475a87628546,0x1d8e64d475686ad876,0x5d981d61cc06ea98a5,0xd07610760875a87568,0xbb00968073261b470,0x736072d872d118d6a,0xa07a41c7648764073c,0xb7e0ecb0e990e850ec,0x60ecd0d530ecc0bae0,0xecf0ecf0ece0d820d5,0x7a20397d1da078e1b0,0x17001da417581da238,0xaa1ab61da81b001da6,0x12d40e686f19d9e1d,0x9701ba81ad81764139,0x83a182b40292839b43,0x3b3c3a6]) (by decide+kernel)
def stop_d_9:=((((stopd9_0++stopd9_1)++(stopd9_2++(stopd9_3++stopd9_4)))++((stopd9_5++(stopd9_6++stopd9_7))++(stopd9_8++(stopd9_9++stopd9_10))))++(((stopd9_11++(stopd9_12++stopd9_13))++(stopd9_14++(stopd9_15++stopd9_16)))++((stopd9_17++(stopd9_18++stopd9_19))++(stopd9_20++(stopd9_21++stopd9_22)))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA (LA stopl9_0 stopl9_1) (LA stopl9_2 (LA stopl9_3 stopl9_4))) (LA (LA stopl9_5 (LA stopl9_6 stopl9_7)) (LA stopl9_8 (LA stopl9_9 stopl9_10)))) (LA (LA (LA stopl9_11 (LA stopl9_12 stopl9_13)) (LA stopl9_14 (LA stopl9_15 stopl9_16))) (LA (LA stopl9_17 (LA stopl9_18 stopl9_19)) (LA stopl9_20 (LA stopl9_21 stopl9_22)))))
def stop_x_9:=toC16 stop_d_9
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stop_n_9:890=stop_d_9.length:=by decide+kernel
abbrev stopL10:=LevelN true stop_T 10
theorem stopg10 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 9 167 167 890 0x7ffffff 0x8000000 (ofL [0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x8000001000,0x200000040,0x40000008000001,0x1000000200000,0x40000008000,0x1000000200,0x200000040000008,0x8000001000000,0x200000040000,0x1000]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fffffffff]) stop_PM stop_QM stop_C16 stop_K16 stop_t.perms stop_x_9 Wp hs=true):stopL10 Wp:=levelStep_fast (nl:=890) (nx:=stop_x_9) hs stop_cfg stop_l_9 stop_n_9 rfl h
def stopd10_0:=stops 40 [0x407f7c3f8578fe087f,0x38fe107f183f8498ff,0x3f9a1ffe0fe2623f85,0xe407f0a51fca0fe4fa,0x81fc2347f243f8878f,0x43fb61fc2747f583fd,0x683fa21fd90ffe07fa,0xf07f0c3f8688ff507f,0x1fc3dc7f603f8ad8fe,0xf883f86b8fe1aa3ff6,0x390fe207]
set_option maxRecDepth 18000 in set_option maxHeartbeats 0 in
theorem stopl10_0:stopL10 stopd10_0:=stopg10 (stoph 1221 167 [0xfcb39cc659ce739e59,0xce7261265259bff397,0x739ce739ce739ce739,0xe2cab627c94e9cf2ce,0x92ce72e257396f98f2,0x59cc79ce55cf2a69a8,0x39cfc69c89c959596e,0x3cb39ce739ce739ce7,0x594492c9a951965627,0xce739cbb203319ce6c,0x31e794b4913941e6d9,0x3512cf84923a8b2dcb,0xacf2ce739ce7273d67,0x2719ce739b1649a4a1,0x4b4598f39cac493b20,0xd44f936ce5d90138ca,0x8616731e7e487ac9a,0xb467d1a15901082c8,0x739ce739ce7cd4e449,0x192e4e73f39ce739ce,0x739716739b0689396f,0xd67a134dcb39cc79ce,0x4686567e72e53f525f,0x72dc8b2739ce73e2b1,0xe49cac9c1594b6bd1e,0x94525359cb72cfcdd4,0x739cda493d46051c14,0x3614df39cf2ce739ce,0x507a2caa544dcac519,0xd6a4b3921a8b262d16,0xcaa432954ac808c673,0x6739589216886a2e68,0x32ce73cb39ce72e6d1,0x97165b95889ca2776a,0xb56539acb983a28cb3,0x298bd256d2592d6b27,0x7351ef49cd30359e40,0x9ce72b536525851634,0x3e75196739e59cbfd5,0xfcd16632b1185504d1,0x7a99face7937941e72,0x4a4e6956a55e982a6,0x9c29ee925e89ba3369,0x96737101283c968996,0x4944967396e59ce731,0x39ce739ce739c91493,0x518d4cb5679595722b,0x984994c5b5253d9251,0xca45724b211529c974,0x1a2cca144df39cc659,0x321259f01d5b39ce64,0x2ccb3459cc6475251d,0x9547753554f8d6663a,0x72a134d3513c524f51,0xed52b9ce739ce739ce,0x782435298c92ce73f2,0x3159a36b2dcb398d52,0x34c0536b4e8d2b0bd4,0x2d1bb478d22748ad29,0xcf4f9490f44c516146,0xb39ce739ca54a64a74,0x129e0a83aa26a2cf8c,0xcb7502958a62e9a2a7,0x292496e9c29f29f492,0x98ea6969c7a5629a22,0xa27e2b3f3e8d43a56e,0x49f892768aea31a8db,0x4e739469c69ce72717,0xa5eaf167396e59b892,0x27139c29c94751e73c,0xd9504d46f5275672df,0x7ed2d14c053674e553,0x90f44f517f46851d14,0xc79ce739ca24b74dc4,0xd15bb4df392892ce7,0xd3274e353bb4ffd2b3,0x4d3293bd25851634bd,0x54055325673d59fab2,0x58a9bafd4cb53934f0,0x8d6ab768e7ab8a942a,0x6b394492c9055930a8,0x2a59ce7271409f892f,0x92a6b3b12df39e522d,0x566eea2bfa8aa63a73,0x94da53cf4ff5441541,0xa520b499d2c14c0533,0xce72612d124851a347,0xa9e6a8da2ce7954759,0xe9bfa7caa09a8aea4b,0x1944fa96ba62ea369,0x255d164eba2c3e92aa,0x5a8e9a2cac494e4967,0x95a9989e292168a8a3,0x3ce794db4a96721130,0xea53b939c9a159252a,0x12548d55457c72ba26,0x30d4d353854ed541b5,0x8da496d47bd28b4acd,0x4aa9aea94aab28b39f,0x2b2dddfa84a832cf8e,0x15a9bead58564bda3b,0xd2c74ffd6797a372ea,0x544f517f480520349b,0x4e726bd1dd59cd5491,0x7625998924a14b94ce,0xb59ce745ace7390514,0xca6b59cf296ebd9ce9,0x6c5672df26531e4caa,0xe547b41cef54bd5835,0xbd4bbd3154f9d41751,0x72d1cd48b524f4a752,0x6727d2c53013613b52,0x3d56b7e9bec4b39f19,0xab7a9e25cd19b49755,0x73ca6fa0e7eaa76ac8,0xe9c3a7869bc2b52356,0x6a562b5ea5a2994ad9,0x2ee8f3a4928dface54,0x2e9ce5fa6727da49ba,0x9f2155b3938b74e739,0x5ba49b9255441a2f45,0xd6f57c516c745bed5c,0x70f64a5feb7fa76a9b,0xec95853bfd15d46753,0x9acec95bfd6c43b524,0x2a2a83a6aab8ab92af,0xbd4fed4718d4c559cf,0x59cac35c3533d4d853,0xd16d46b521f4a051f5,0xa9cb72e9609c90744b,0xaca53459f2a55b2119,0x59dce8ba64a731e53d,0xa9f0ab36b0eab8f33,0xa5a3128e4a3fe960a7,0x561d45714297292468,0x9538d525558559b57d,0x44a5869b967c717548,0xc115e4c9ce500a47e9,0xcaba62a4e6a35eb3db,0x97aad6ad2abfeb13a8,0x6769c8a8cea49a9daa,0x904a48e948a59698ea,0x2744d1229e09fe92ae,0x3b552f55ad5a557fd6,0xa6efc5167c719d4935,0x9dd59416924a526966,0xb3e3842bc46139939c,0xa9bcc6da66a4eda37e,0xdaa7aabcab66b06ac6,0x29d0a7faa3aa942a7,0xf2a42e92aa53e96ca7,0x13a57a7324a0a2ce8]) (by decide+kernel)
def stopd10_1:=stops 3 [0x4e1bc00de007f]
set_option maxHeartbeats 0 in
theorem stopl10_1:stopL10 stopd10_1:=stopg10 (stoph 113 229 [0x80584050c049803e42,0x101e123071406bc060,0x133c400021b03ff020,0x8bc23a84030402040,0xd502b00293090a08fc,0x404032b031202f402,0x80407040604050342,0x35f034c0356040904,0xb03ca040a03b603a4,0x40f040e040d040c04,0x11041003d803d003d5,0xd04dc3f603f5041204,0xc180b100a20093807,0x40403c4460e300d80,0x8d082c082a08280826,0x817a816b0158814a04,0xc820c020b81960189,0x20d81db81d2820d02,0x10020f820f020e820e,0x61123447d11f41ff02,0x30802c6028a025001f,0x10180f191838e03620,0xa017b016b8159014a8,0x1dc01d30196818]) (by decide+kernel)
def stop_d_10:=(stopd10_0++stopd10_1)
theorem stop_l_10:stopL10 stop_d_10:=(LA stopl10_0 stopl10_1)
def stop_x_10:=toC16 stop_d_10
set_option maxHeartbeats 0 in
theorem stop_n_10:43=stop_d_10.length:=by decide+kernel
def stop_d_11:=stops 1 [63]
set_option maxHeartbeats 0 in
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nl:=43) (nx:=stop_x_10) (stoph 24 167 [0x9ce04e6e24b39ce739,0x19ce739ce739ce73]) stop_cfg stop_l_10 stop_n_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 12 := lowSearch stop_B stop_l_11 (by decide +kernel)

def T_raw : Nat := 9837269189620217653
def wit : Circuit := ⟨[⟨.or,[3,4]⟩,⟨.or,[2,0]⟩,⟨.or,[3,2]⟩,⟨.and,[8,5]⟩,⟨.and,[9,6]⟩,⟨.not,[8]⟩,⟨.and,[1,9]⟩,⟨.or,[11,1]⟩,⟨.and,[13,7]⟩,⟨.or,[14,10]⟩,⟨.and,[12,0]⟩,⟨.not,[15]⟩,⟨.and,[16,4]⟩,⟨.or,[17,18]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 0) (p1 := 1) (p2 := 5) (p3 := 7) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_127662__k14

theorem PEqualNP.Outside.V_meta_127662__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9837269189620217653 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_127662__k14.upper, PEqualNP.Outside.V_meta_127662__k14.lower⟩
