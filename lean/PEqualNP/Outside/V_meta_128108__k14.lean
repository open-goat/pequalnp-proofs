import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128108__k14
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
def q8e (vs:LN) (w vi vj:Nat) (ng:B) (r:Nat):Nat:=let q:=q8 vs w r;Nat.lor q (if q.testBit vi^^ng then Nat.pow 2 vj else 0)
def r3e (u:B) (R:LN) (T:Nat) (R':LN) (G d:Nat) (vs:LN) (w vi vj:Nat) (ng fl:B):B:=
 (!fl||u)&&Nat.blt w 64&&Nat.blt vj 6&& !(vs.contains vj)&& !(m6 w vj)&&R.all (Nat.blt · 6)&&vs.all (fun v=>R.contains v&& !(m6 w v))&&q6 vs&&(range vs.length).all (fun j=>Nat.blt j 6&&R'.contains j)&&(range 64).all (fun r=>let q:=q8e vs w vi vj ng r;m6 d q&&((m6 T q^^fl)==m6 G r))
theorem mkSliceEq {u R T E R' E' G d L vs w vi vj ng fl} (_ :baseOK T R E=true) (hB':baseOK G R' E'=true) (hL:LowN u R' G L) (h:r3e u R T R' G d vs w vi vj ng fl=true):SliceProp u R T (d,L,vs,fl):=fun hu=>by
 have b':=o3 hB'
 simp only [r3e,m7,ba,ae,mem_range,bo,bq,bn,bl,cm,decide_eq_true_eq] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,w6⟩,vj6⟩,vjn⟩,wjv⟩,R6⟩,hvs⟩,hnd⟩,hR'⟩,hr⟩:=h
 have ndv:vs.Nodup:=by clear hvs hR' hr vjn;induction vs with | nil=>exact .nil | cons _ _ ih=>simp only [q6,ba,bn,cm,decide_eq_false_iff_not] at hnd;exact nc.mpr ⟨hnd.1,ih hnd.2⟩
 have r0:∀ (vs:LN) w r,w<64->(∀ v ∈ vs,v<6)->q8 vs w r<64:=fun vs=>by
  induction vs with | nil=>exact fun _ _ hw _=>hw | cons v vs ih=>intro w r hw hv;exact ih _ _ (by change Nat.lor w _<2^6;refine Nat.or_lt_two_pow hw ?_;split;exact Nat.pow_lt_pow_right (by decide) (hv v (.head _));decide) fun x hx=>hv x (.tail _ hx)
 have r0e:∀ r,q8e vs w vi vj ng r<64:=fun r=>by unfold q8e;change Nat.lor _ _<2^6;exact Nat.or_lt_two_pow (r0 vs w r w6 fun v hv=>R6 v (hvs v hv).1) (by split;exact Nat.pow_lt_pow_right (by decide) vj6;decide)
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
 let f:a4->a4:=fun r=>⟨q8e vs w vi vj ng r.val,r0e r.val⟩
 have hne:∀ r i,i≠vj->(q8e vs w vi vj ng r).testBit i=(q8 vs w r).testBit i:=fun r i hi=>by unfold q8e;rw [n3,q9,decide_eq_false hi,baf,bof]
 have hvjn:vj ∉ vs:=decide_eq_false_iff_not.mp vjn
 have heq:∀ r,(q8e vs w vi vj ng r).testBit vj=((q8 vs w r).testBit vi^^ng):=fun r=>by unfold q8e;rw [n3,r1 vs w r vj hvjn,wjv,bfo,q9,decide_eq_true rfl,bat]
 have hav:∀ a ∈ o1 R,g2 ((o1 R').map h8) (q3 f (h8 a)):=fun a ha=>by
  obtain ⟨i,hi,rfl⟩:=mm.mp ha;have i6:=R6 i hi
  by_cases ivj:i=vj
  · subst ivj
    by_cases ivi:vi ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp ivi;obtain ⟨j6,jR⟩:=hR' j hj
      have hb:∀ r:a4,c1 (f r) (m4 (m9 i))=(c1 r (m4 (m9 j))^^ng):=fun r=>by rw [n1,n1,o5 ⟨i,i6⟩ (f r),o5 ⟨j,j6⟩ r];exact (heq r.val).trans (by rw [r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2])
      cases ng
      · rw [show q3 f (h8 (m4 (m9 i)))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;simpa only [Bool.xor_false] using hb r];exact .inl (m3m (m3m jR))
      · rw [show q3 f (h8 (m4 (m9 i)))=f6 (h8 (m4 (m9 j))) from funext fun r=>by change c1 (f r) _ = !(c1 r _);simpa only [Bool.xor_true] using hb r];exact h1 (.inl (m3m (m3m jR)))
    · exact .inr (.inl ⟨w.testBit vi^^ng,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),heq r.val,r1 vs w r.val vi ivi]⟩)
  · by_cases iv:i ∈ vs
    · obtain ⟨j,hj,rfl⟩:=mem_iff_getElem.mp iv;obtain ⟨j6,jR⟩:=hR' j hj
      rw [show q3 f (h8 (m4 (m9 vs[j])))=h8 (m4 (m9 j)) from funext fun r=>by change c1 (f r) _ =c1 r _;rw [n1,n1,o5 ⟨vs[j],i6⟩ (f r),o5 ⟨j,j6⟩ r,hne r.val vs[j] ivj];exact r2 vs w r.val j hj ndv fun x hx=>(hvs x hx).2]
      exact .inl (m3m (m3m jR))
    · exact .inr (.inl ⟨w.testBit i,funext fun r=>by change c1 (f r) _ =_;rw [n1,o5 ⟨i,i6⟩ (f r),hne r.val i ivj];exact r1 vs w r.val i iv⟩)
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
  let mz:=Nat.land z d;let cz:=Nat.beq mz 0||Nat.beq mz d
  let gz:=cz||u1 d P mz
  let ma:=Nat.land a d;let ca:=Nat.beq ma 0||Nat.beq ma d
  if (u|| !gz)&& !(ca||u1 d P ma) then false else
  let mb:=Nat.land b d;let cb:=Nat.beq mb 0||Nat.beq mb d
  if (v|| !gz)&& !(cb||u1 d P mb) then false else
  match u2 d P r 0 with
  | none=>false
  | some s0=>
   let s:=Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif u&&ca then 1 else 0) (bif v&&cb then 1 else 0)))
   if gz then Nat.blt (Nat.add k cp) (Nat.add cL s)
   else Nat.blt (Nat.add (Nat.add k cp) 1) (Nat.add cL s)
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
 obtain ⟨hka',h⟩:=hk (u|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 obtain ⟨hkb',h⟩:=hk (v|| !(u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d))) _ _ h
 have hka:u=true->(u3 d a||u1 d P (Nat.land a d))=true:=fun hu=>hka' (by rw [hu];rfl)
 have hkb:v=true->(u3 d b||u1 d P (Nat.land b d))=true:=fun hv=>hkb' (by rw [hv];rfl)
 cases hr0:u2 d P r 0 with | none=>rw [hr0] at h;cases h | some s0=>
  rw [hr0] at h;dsimp only at h;obtain ⟨h1,hs0⟩:=u5 r 0 s0 hr0;simp only [Nat.zero_add] at hs0
  have hs:s0+((bif u3 d (n0 o a b) then 1 else 0)+((bif u&&u3 d a then 1 else 0)+(bif v&&u3 d b then 1 else 0)))=r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0)):=by
   rw [<-hs0];unfold r5;cases u<;>cases v<;>simp only [bfa,bta,bcf,bct]<;>omega
  have key:∃ q b',g4 (rt.map h8) q b'/\t0 f b' P/\g2 b' (r9 f (n0 o a b))/\(∀ w,g2 bk w->g2 b' w)/\k+q<cL+(r6 d r+r5 d (n0 o a b)+((bif u then r5 d a else 0)+(bif v then r5 d b else 0))):=by
   cases hz:u3 d (n0 o a b)||u1 d P (Nat.land (n0 o a b) d)
   · have z':=hz;unfold u3 at z';simp only [z',bf,↓reduceIte,bl] at h
     have ha':(u3 d a||u1 d P (Nat.land a d))=true:=hka' (by rw [hz];simp only [bnf,Bool.or_true])
     have hb':(u3 d b||u1 d P (Nat.land b d))=true:=hkb' (by rw [hz];simp only [bnf,Bool.or_true])
     obtain ⟨n,n1,n2,n3,n4⟩:=t7 o a b hr hP (av hP ha') (av hP hb')
     exact ⟨_,n,n1,n2,n3,n4,by simp only [Nat.add_eq] at h;unfold u3 at hs;rwa [hs] at h⟩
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
abbrev Tabs:=L u0×LN×LN
def Tabs.cuts (t:Tabs):L u0:=t.1
def Tabs.mts (t:Tabs):LN:=t.2.1
def Tabs.xts (t:Tabs):LN:=t.2.2
abbrev q0:=Nat×Nat×Nat×L (L u0)×L (L (L LN))
abbrev ST:=Option u0×Option u0×Option u0×Option u0×LN
def k7o (k:Nat) (r:LN) (a b z:Nat) (u v:B):Option u0->B | none=>false | some ct=>k7b_2 k r a b z u v ct
def ab0nx (c:q0) (r:LN) (a b z:Nat) (u v:B) (i:Nat):B:=
 let (_,_,n0,_,nx):=c
 match aa82 nx (Nat.sub i n0) with | some s=>let kd:=p1 r a b z u v;Nat.beq kd.length s.length&&kd.all (p0 · s) | none=>false
def ab1:L N4->LN | []=>[0] | (_,_,_,kw)::ws=>match ab1 ws with | []=>[kw] | sf::sfs=>Nat.lor kw sf::sf::sfs
def ab2s (c:q0) (pq:LN) (a b z:Nat) (u v:B):ST->Option ST
 | (ct0,ct1,ct2,ct3,rest)=>
  if k7o c.2.1 pq a b z u v ct0 then some (ct0,ct1,ct2,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct1 then some (ct1,ct0,ct2,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct2 then some (ct2,ct0,ct1,ct3,rest)
  else if k7o c.2.1 pq a b z u v ct3 then some (ct3,ct0,ct1,ct2,rest)
  else match rest with
   | []=>none
   | i::tl=>
    if Nat.blt i c.2.2.1 then
     match aa8 c.2.2.2.1 i with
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
 let cs:=c.2.2.2.1;k7b_0l c (aa8 cs 0) (aa8 cs 1) (aa8 cs 2) (aa8 cs 3) T bm pn rm P Q Ws hs
def ab9 (u:B) (T k n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)) (nx:L (L (L LN))) (Ws:L LN) (hs:LN):B:=
 u&&k7b_0 (am,k,n0,cs,nx) T bm pn rm P Q Ws hs
abbrev TabsP (u:B) (R:LN) (T:Nat) (t:Tabs):Prop:=
 u=true->(∀ c ∈ t.cuts,u9 R T c)/\t.mts.all (fun p=>Nat.blt p 64&&T.testBit p)=true/\t.xts.all (fun n=>Nat.blt n 64&& !(T.testBit n))=true
def ac0 (T:Nat) (t:Tabs):B:=t.mts.all (fun p=>Nat.blt p 64&&m6 T p)&&t.xts.all (fun n=>Nat.blt n 64&& !(m6 T n))
theorem mkTabsP {u R T t} (hc:u=true->∀ c ∈ t.cuts,u9 R T c) (h:ac0 T t=true):TabsP u R T t:=fun hu=>by simp only [ac0,m7,ba] at h;exact ⟨hc hu,h.1,h.2⟩
abbrev q1 (t:Tabs) (k:Nat) (nx:L LN):q0:=(2^(t.mts.length*t.xts.length) - 1,k,t.cuts.length,toC16 t.cuts,toC256 nx)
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
theorem ad0nx {R T t k nx r a b o u v hi} (_ :TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 r a b (n0 o a b) u v).Nodup) (h:ab0nx (q1 t k nx) r a b (n0 o a b) u v hi=true):k9 (m4 T) k (o9 r a b (n0 o a b) u v):=by
 unfold ab0nx q1 at h;dsimp only at h
 cases hn1:aa82 (toC256 nx) (Nat.sub hi t.cuts.length) with
 | none=>rw [hn1] at h;cases h
 | some sn=>
  rw [hn1] at h;simp only [ba] at h;obtain ⟨hl,h0⟩:=h
  have ha:=ae.mp h0;rw [<-p2]
  exact m0 (a0 (p2 ..▸nk) (by simp only [length_map];exact be hl) fun w hw=>by obtain ⟨x,hx,rfl⟩:=mm.mp hw;obtain ⟨y,hy,he⟩:=an.mp ((p0_eq ..).symm.trans (ha x hx));exact mm.mpr ⟨y,hy,by rw [be he]⟩).symm (hn sn (aa92 hn1))
theorem ab2s_pres {R T t k nx pq a b z u v st st'} (ht:TabsP true R T t) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b z u v st=some st'):stOk R T st':=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · cases h;exact ⟨h0,h1,h2,h3⟩
 · split at h
   · cases h;exact ⟨h1,h0,h2,h3⟩
   · split at h
     · cases h;exact ⟨h2,h0,h1,h3⟩
     · split at h
       · cases h;exact ⟨h3,h0,h1,h2⟩
       · cases rest with | nil=>cases h | cons i tl=>
         dsimp only at h;split at h
         · cases hg:aa8 (toC16 t.cuts) i with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | (cases h;exact ⟨(ht rfl).1 ct (aa9 hg),h0,h1,h2⟩) | cases h
         · split at h <;> first | (cases h;exact ⟨h0,h1,h2,h3⟩) | cases h
theorem ab2s_ok {R T t k nx pq a b o u v st st'} (ht:TabsP true R T t) (hn:∀ s ∈ nx,k9 (m4 T) k (s.map m4)) (nk:(o9 pq a b (n0 o a b) u v).Nodup) (hs:stOk R T st) (h:ab2s (q1 t k nx) pq a b (n0 o a b) u v st=some st'):k9 (m4 T) k (o9 pq a b (n0 o a b) u v):=by
 rcases st with ⟨ct0,ct1,ct2,ct3,rest⟩;obtain ⟨h0,h1,h2,h3⟩:=hs;unfold ab2s at h;dsimp only at h
 split at h
 · exact k7o_ok h0 ‹_›
 · split at h
   · exact k7o_ok h1 ‹_›
   · split at h
     · exact k7o_ok h2 ‹_›
     · split at h
       · exact k7o_ok h3 ‹_›
       · cases rest with | nil=>cases h | cons i tl=>
         dsimp only at h;split at h
         · cases hg:aa8 (toC16 t.cuts) i with | none=>rw [hg] at h;cases h | some ct=>rw [hg] at h;dsimp only at h;split at h <;> first | exact v0 ((ht rfl).1 ct (aa9 hg)) ‹_› | cases h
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
    · exact m0 pm (aa6 ht'.2.1 ht'.2.2 hm.1 km hm.2)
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
def ad7 (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN):B:=
 Nat.beq n0 t.cuts.length&&Nat.beq pn (Nat.pow 2 t.xts.length)&&Nat.beq bm (Nat.sub (Nat.pow 2 t.xts.length) 1)&&Nat.beq rm (z7 t.xts.length t.mts.length)&&Nat.beq am (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)&&(P==t.mts.map (Nat.pow 2))&&(Q==t.xts.map (Nat.pow 2))
def DagCfg (u:B) (R:LN) (T:Nat) (E:L N3) (t:Tabs) (n0 bm pn rm am:Nat) (P Q:LN) (cs:L (L u0)):Prop:=
 baseOK T R E=true/\TabsP u R T t/\n0=t.cuts.length/\pn=Nat.pow 2 t.xts.length/\bm=Nat.sub (Nat.pow 2 t.xts.length) 1/\rm=z7 t.xts.length t.mts.length/\am=Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1/\P=t.mts.map (Nat.pow 2)/\Q=t.xts.map (Nat.pow 2)/\cs=toC16 t.cuts
theorem mkDagCfg {u R T E t n0 bm pn rm am P Q} (hB:baseOK T R E=true) (ht:TabsP u R T t) (hc:ad7 t n0 bm pn rm am P Q=true):DagCfg u R T E t n0 bm pn rm am P Q (toC16 t.cuts):=by
 simp only [ad7,ba,bq] at hc;obtain ⟨⟨⟨⟨⟨⟨h0,hpn⟩,hbm⟩,hrm⟩,ham⟩,hP⟩,hQ⟩:=hc
 exact ⟨hB,ht,be h0,be hpn,be hbm,be hrm,be ham,hP,hQ,rfl⟩
theorem aa8_u9o {R T} {cs:L u0} (hc:∀ c ∈ cs,u9 R T c) (i:Nat):u9o R T (aa8 (toC16 cs) i):=by
 cases h:aa8 (toC16 cs) i with | none=>trivial | some ct=>exact hc ct (aa9 h)
theorem levelStep_fast {u R T E t k nt Wp n0 bm pn rm am P Q cs nx} (hs:LN) (hC:DagCfg u R T E t n0 bm pn rm am P Q cs) (hI:LevelN u T k nt) (hnx:nx=toC256 nt) (h:ab9 u T k n0 bm pn rm am P Q cs nx Wp hs=true):LevelN u T (k+1) Wp:=fun hu=>by
 subst hu;obtain ⟨hB,ht,e0,epn,ebm,erm,eam,eP,eQ,ecs⟩:=hC
 subst e0 epn ebm erm eam eP eQ ecs hnx;unfold ab9 k7b_0 at h;rw [bta] at h;dsimp only at h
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
def rf (s:BS):BS:=if 30≤s.2.1 then s else match s.2.2 with | []=>s | w::ws=>(s.1+(w<<<s.2.1),s.2.1+1024,ws)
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
 | 0,st,a=>(a,st)
 | n+1,st,a=>
  let s:=rf st
  if s.1%2=0 then rSt ws w n (adv s 7) (ad8 ws ((s.1>>>1)&&&63)::a)
  else rSt ws w n (adv s (w+1)) (ad8 ws ((s.1>>>1)&&&((1<<<w)-1))::a)
def mW:List Nat→Nat→List Nat | [],_=>[] | a::as,m=>if m%2=1 then a::mW as (m>>>1) else mW as (m>>>1)
def iW (v:Nat):List Nat→List Nat | []=>[v] | w::ws=>if Nat.ble v w then v::w::ws else w::iW v ws
def gW:List Nat→List Nat→List Nat | [],t=>t | v::vs,t=>iW v (gW vs t)
def rSs (rs:List Nat) (ws:List (List Nat)) (w nw:Nat):Nat→Nat→List Nat→BS→List (List Nat)
 | 0,_,_,_=>[]
 | n+1,pm,pn,st=>
  let s:=rf st
  let (rm,s1):=if s.1%2=0 then (pm,adv s 1) else ((s.1>>>1)&&&((1<<<nw)-1),adv s (nw+1))
  let s1:=rf s1;let kp:=mW pn s1.1;let s2:=rf (adv s1 pn.length)
  let (nn,s3):=if s2.1%2=0 then (1,adv s2 1) else if (s2.1>>>1)%2=0 then (2,adv s2 2) else if (s2.1>>>2)%2=0 then (0,adv s2 3) else ((s2.1>>>3)&&&15,adv s2 7)
  let p:=rSt ws w nn s3 kp
  gW (mW rs rm) (gW p.1 [])::rSs rs ws w nw n rm p.1 p.2
def states (rs:List Nat) (ws:List (List Nat)) (w n:Nat) (d:List Nat):List (List Nat):=rSs rs ws w rs.length n 0 [] (0,0,d)
def u8 (w:Nat):List Nat:=[w&&&0xffffffffffffffff,(w>>>64)&&&0xffffffffffffffff,(w>>>128)&&&0xffffffffffffffff,(w>>>192)&&&0xffffffffffffffff,(w>>>256)&&&0xffffffffffffffff,(w>>>320)&&&0xffffffffffffffff,(w>>>384)&&&0xffffffffffffffff,(w>>>448)&&&0xffffffffffffffff]
def gB:List Nat->List (List Nat) | a::b::r=>(u8 a++u8 b)::gB r | [a]=>[u8 a] | []=>[]
def uCg:Nat->Nat->List (Nat×Nat×Nat)×Nat
 | 0,w=>([],w)
 | n+1,w=>let (gs,w'):=uCg n (w>>>12);((w&&&3,(w>>>2)&&&31,(w>>>7)&&&31)::gs,w')
def uCc:Nat->Nat->List (Nat×List (Nat×Nat×Nat))
 | 0,_=>[]
 | n+1,w=>let (gs,w'):=uCg ((w>>>8)&&&7) (w>>>11);(w&&&255,gs)::uCc n w'
def uC (ws:List Nat):List (Nat×List (Nat×Nat×Nat)):=ws.flatMap fun w=>uCc (w&&&255) (w>>>8)
end Packed
open Packed
abbrev LA:=@LevelN_append
def g_bank:=gB [0xaa00aa00aa00aaf0f0f000f0f0f0002a2a2a2a2a2a2a2affffff00ffffff003030303030303030ff000000ff000000ffffffffaaaaaaaac0c0c0c0c0c0c0c0,0xaaaa0000aaaa00f000f000f000f00000f0f00000f0f0fffff000fffff0000000ff000000ff00ffffc0c0ffffc0c0ffaaffaaffaaffaaffc0ffc0ffc0ffc0,0x8888888888888888a0a0a0a0a0a0a0a02222222222222222ffccccccffcccccc00cc00cc00cc00ccffffaaaaffffaaaafcfcfcfcfcfcfcfcffffccccffffcccc,0xffffffff00aa00aaf0f0c0c0f0f0c0c0fcf0fcf0fcf0fcf0fff0f0f0fff0f0f03333000033330000ff2aff2aff2aff2a0000cccc0000ccccf000f000f000f000,0xcc00cc00cc00cc00fc00fc00fc00fc00eeeeeeeeeeeeeeee00aaaaaa00aaaaaa3f3f3f003f3f3f003f2a3f2a3f2a3f2affccffccffccffcc5050505050505050,0xf000f000f000f00fffff0f0fffff0f0eaeaeaeaeaeaeaeacc00ff00cc00ff000f0f00000f0f0000f8f8f8f8f8f8f8f8cccccc00cccccc000a0a0a0a0a0a0a0a,0xccc0ccc0ccc0ccc0aa00aa00aa00aa00f0c0f0c0f0c0f0c0002a002a002a002affffaa00ffffaa00aaaaaa00aaaaaa003f3f3f3f2a2a2a2af0a0f0a0f0a0f0a0,0xff00ff00aa00aafcfc0000fcfc00000c0c0c0c0c0c0c0c33003300330033000a0a0aaa0a0a0aaaffffffff0000aaaafff0fff0fff0fff0ffffffffa0a0a0a0,0xffc00000ffc022aa22aa22aa22aaff30ff30ff30ff30aaaa0000aaaa0000ffffff00ffffaa0000cccccc00cccccc000000f0000000f00aaa0aaa0aaa0aaa,0xfff00000fff0ffffffc0ffffffc0ffff3030ffff3030d5d5d5d58080808033000000330000000f0000000f000000ffffffff2a2a2a2af030f030f030f030,0xfaaafaaafaaafaaa00c000c000c000c0ffff2a2affff2a2afc000000fc0000000f0f0f000f0f0f003f003f003f003f00d0d0d0d0d0d0d0d0f020f020f020f020,0xf3f3f0f0f3f3f0f0f0f0f0c0f0f0f0c0aa000000aa0000004444444444444444cfcfcf00cfcfcf000000ffff0000aaaafafafafafafafafa0000c0c00000c0c0,0xc4c4c4c4c4c4c4c40300ff000300ff0033333300333333008a8a8a8a8a8a8a8a000000aa000000aac0c0c000c0c0c000ffff00ccffff00cc5500550055005500,0xff00ff00aa00aa0003030000030300008888aaaa8888aaaa303030f0303030f0000000cc000000ccffffffff88888888f0f05050f0f050503333333322222222,0xff330000ff330000ff50ff50ff50ff50ff22ff22ff22ff22f0f03030f0f03030ff55ff55aa00aa00f0f0f0f0a0a0a0a0ffff0a0affff0a0af050f050f050f050,0xf0faf0faf0faf0fa00fcfcfc00fcfcfca8a8a8a8a8a8a8a8cfcccccccfcccccc00ff00cc00ff00cccccc0000cccc0000c0c0c0c0d0d0d0d0ccccc0c0ccccc0c0,0xfcf0f0f0fcf0f0f0aa88aa88aa88aa88808080808080808000ff00c000ff00c0ffcc0000ffcc00000000ffcc0000ffcc0f0a0f0a0f0a0f0aff550000ff550000,0xf000ff00f000ff00fffffffff000f0000fff0fff0aaa0aaafcf00000fcf00000ff00ffc0ff00ffc0fc00ff00fc00ff0055555500555555007070707070707070,0xffaa0000ffaa33ff000033ff000000fc00fc00fc00fcff00f000ff00f0000ccc0ccc0ccc0cccffa0ffa0ffa0ffa00a0a2a2a0a0a2a2affff8888ffff8888,0xcccccccc88888888cccc8888cccc8888eeaaeeaaeeaaeeaa02aaaaaa02aaaaaaffff0f0fffff0a0af0f0fff0f0f0fff0fafafaaafafafaaacc88cc88cc88cc88,0x300030003000300ffff5050ffff5050f0f0f030f0f0f030ccccffccccccffcc0f0f0f0f0a0a0a0a77770000777700000300000003000000c0c0c0c0c4c4c4c4,0x202020202020202cc000000cc000000ff005500ff005500ee00ee00ee00ee00f0f0a0a0f0f0a0a0fff0ffc0fff0ffc0ffffffffaaaaaa00aa2aaa2aaa2aaa2a,0xff00fc00ff00fc00f3f0f0f0f3f0f0f000ff00aa00ff00aaffffffccffffffcc0a2a0a2a0a2a0a2a3030300030303000c8c8c8c8c8c8c8c82222000022220000,0xf0f00000f0f05050ffff2222ffff2222c0ccc0ccc0ccc0ccf0f0f0a0f0f0f0a0ffeaffeaffeaffea2a2a2aaa2a2a2aaa3f3f2a2a3f3f2a2afff00000fff00000,0xfa2afa2afa2afa2aaa22aa22aa22aa223322332233223322aaaa00aaaaaa00aaffffcc00ffffcc000000fcfc0000fcfcf8f80000f8f80000ffffffff0aaa0aaa,0xf0c0c0c0f0c0c0cffffffaaffffffaa000000ff000000aa0c0c0ccc0c0c0cccffffffff22222222aaaa2a2aaaaa2a2affff00c0ffff00c0f0f0f0f0f0a0f0a0,0x3333303033333030f0fafafaf0fafafadd00ff00dd00ff00fcfc00fcfcfc00fc00ea00ea00ea00ea50f050f050f050f000f0f0f000f0f0f0ff00cc00ff00cc00,0xa000a000a000a000f000f050f050f0ff80ff80ff80ff80ff3fff3fff2aff2accccc000ccccc000aaaaffaaaaaaffaaffff00aaffff00aaaaaa8888aaaa8888,0xf0c0f0c0f0c0f0cffffffffaa00aa00f0f0f050f0f0f050c0c0c0ccc0c0c0ccc0eac0eac0eac0eafffcfcfcfffcfcfcaaa8a8a8aaa8a8a88c8c8c8c8c8c8c8c,0xf5f0f5f0f5f0f5f0f0f0fafaf0f0fafacccccc0ccccccc0cffff3f3fffff2a2affffff00aaaaaa00ff00ffccff00ffcc333033303330333022aaaaaa22aaaaaa,0x20aaaaa020aaaaaffffa0a0ffffa0a0ff88ff88ff88ff88b0b0b0b0b0b0b0b0aaaa8080aaaa8080ffffff30ffffff300030003000300030fffffffffaaafaaa,0xc0c0c0c080808080fffff0c0fffff0c0ffd5ffd5aa80aa80e0e0e0e0e0e0e0e0555500005555000000ff000000ff0000fafaf0f0fafaf0f0eecccccceecccccc,0x30f0000030f0000ff030000ff0300000f0f0c0c0f0f0c0c88aaaaaa88aaaaaa7700770077007700aaaaa0a0aaaaa0a0fffff030fffff030ffff3f00ffff3f00,0xf080f080f080f0802a2aff2a2a2aff2a0f0a0faa0f0a0faa3a3a3a2a3a3a3a2a3f3f30003f3f3000fcfcf0f0fcfcf0f00e0e0e0e0e0e0e0e3330303033303030,0xfaf0f0f0faf0f0f05500ff005500ff00aaaaa8a8aaaaa8a8babababababababaffffffff0a0a0a0a000000c0000000c0ffffffffffaaffaa00d000d000d000d0,0xffffc000ffffc0003a2a3a2a3a2a3a2af0f0f000f0f0f050ff33ff33ff22ff22f3f30000f3f30000cccceeeecccceeee2200000022000000ee000000ee000000,0xfd00fd00fd00fd0030f030f030f030f0005000500050005000f000c000f000c0c0c0ffc0c0c0ffc0fcfcfcccfcfcfcccffffffff002a002ac0c0c0f0c0c0c0f0,0xd500d500800080302030203020302088aa88aa88aa88aacc44cc44cc44cc4400ee00ee00ee00ee0000eeee0000eeeeeeee0000eeee0000cc00ee00cc00ee00,0xfa00fa00fa00faffffffff0a0a0aaa0000ffff0000ffaaffff0000ffff5050ffc0ffc0aa80aa80ffff3333ffff2222cfcfc000cfcfc0003333300033333000,0xf500f500f500f500ff00ffaaff00ffaafff0ff50fff0ff50aa80aa80aa80aa800000a0a00000a0a0ccccccc0ccccccc0fafaeaeafafaeaeaffffffffffffaaaa,0xaaa0aaa0aaa0aaa03333222233332222fcff0000fcff000003ff000003ff0000fffffcfcfffffcfcaa888888aa8888880707000007070000fcf0fff0fcf0fff0,0x3f3f00002a2afffffffff0a0f0a0d5d5d500d5d5d500003f003f002a002affc0ffc0eac0eac0ff2aff2aaa2aaa2a0f0f0aaa0f0f0aaaf0f00000f0f00000,0xaaa0a0a0aaa0a0a0c0f0c0f0c0f0c0f0ffd0ffd0ffd0ffd0ff70ff70ff70ff70ffffffff000000aa00000000505050500000ff300000ff30cfcfcfcf8a8a8a8a,0xa0aaa0aaa0aaa0aaf0fcfcfcf0fcfcfcff0c0c0cff0c0c0ccceeeeeecceeeeee33cccccc33cccccc3300ff003300ff000000fcf00000fcf00202aaaa0202aaaa,0xc0d0c0d0c0d0c0d0eac0eac0eac0eac00f003f000f003f000000ff2a0000ff2affffff2affffff2affffccccffff8888ffffc0c0aaaa80807777777722222222,0xfff3f0f0fff3f0f0ff44ff44ff44ff44c080c080c080c080aaaaaa80aaaaaa8080aa80aa80aa80aaffff3300ffff3300d5c0d5c0d5c0d5c0c0c8c0c8c0c8c0c8,0x44cc44cc44cc44ccfff0ccc0fff0ccc0ff33ff00ff33ff000a0000000a000000a0aaaaaaa0aaaaaa0022222200222222000a0a0a000a0a0a7700000077000000,0xaaaaaa2aaaaaaa2affff8080ffff8080f0f0f020f0f0f020ffd5ffd5ff80ff8000ff00f000ff00f0cccc00cccccc00ccaaaa2222aaaa2222cccc4444cccc4444,0xafafaf00afafaf00ffff4444ffff44440088008800880088ffff8a8affff8a8a5540554055405540222222aa222222aafff0ff30fff0ff30eaeaeac0eaeaeac0,0x8800ff008800ff00aaaaaa0aaaaaaa0a40404040404040405555404055554040fffffff0fffffff0ff00fff0ff00fff0cfcf8a8acfcf8a8a00002a2a00002a2a,0xffff0c0cffff0c0ccececececececece3232323232323232222a222a222a222afcfcfc00fcfcfc0055445544554455440f0500000f0500000c0c0f0c0c0c0f0c,0xa0a0a000a0a0a000f070f070f070f070c0c0c0c0c080c080ffaaff2affaaff2a3f3f3f3f3f2a3f2a3f3f3fff2a2a2aaaf030f030f020f020ffffccccaaaa8888,0xbbbbbb00bbbbbb00aaaaaa88aaaaaa88555555aa555555aa00000000550055000000f0c00000f0c0ffffffffeaeaeaead500d500d500d500c0c4c0c4c0c4c0c4,0x8888ff888888ff8800f0fcf000f0fcf0c000c000c000c000fcccfcccfcccfcccaaeeaaeeaaeeaaeefffff050fffff05000005050000050500000fafa0000fafa,0xf0c00000f0c0000cfcfcccccfcfcccc33ff30f033ff30f0fcfcfffcfcfcfffcfdfd0000fdfd000077777070777770700c00ff000c00ff00fff0fcf0fff0fcf0,0xdddddd00dddddd00eeeeee00eeeeee00c0c0c080c0c0c0800a8a0a8a0a8a0a8acfcfcfc0cfcfcfc00eee0eee0eee0eee55aaaaaa55aaaaaaf0ff0000f0ff0000,0xffffffff00a000a04c4c4c4c4c4c4c4ca0f0a0f0a0f0a0f000000aaa00000aaaffaaff80ffaaff80f0f000c0f0f000c03030baba3030babacf8acf8acf8acf8a,0xf8f80000f8f8c0ccccccc0ccccccff000300ff0003002aaa2aaa2aaa2aaaaaaa0a0aaaaa0a0a505050f0505050f0ff33ff33aa22aa22ffffffff8a8a8a8a,0xcc00cf00cc00cf000c000f000c000f00ffccf0c0ffccf0c0f3fff0f0f3fff0f0f3000000f3000000fffc0000fffc0000aa00ff00aa00ff00000aaaaa000aaaaa,0xfdf0fdf0a8a0a8af0f000f0f0f000f0f0000000f00000000f0f0a0a0f0f0a0a88cc88cc88cc88ccf0fcf0fcf0fcf0fcffaaaaaaffaaaaaacceecceecceeccee,0x44cc000044cc3b2a3b2a3b2a3b2affffff22ffffff22f5f5f555a0a0a000ffffff55aaaaaa00555555ff000000aa2020202070707070cacacaeacacacaea,0xff00c000ff00c0002a2a3f2a2a2a3f2a00000ccc00000cccffffccc0ffffccc0ff0fff0fff0aff0ad580d580d580d58055ff55ff00aa00aaba30ba30ba30ba30,0xff008800ff0088f0f08080f0f08080ffffffffaaaa8080a0a0b0b0a0a0b0b0eaeaea00eaeaea00ffffc0ccffffc0ccf000c000f000c000f0f0c000f0f0c000,0xffffcc44ffffcc4422222a2a22222a2a55aa55aa55aa55aacccc0c0ccccc0c0c50d050d050d050d0ffffff50ffffff50ff0aff0aff0aff0affffff44ffffff44,0x22aa00aa22aa00aafdf0fdf0fdf0fdf0f800ff00f800ff00cccccc88cccccc88aaaaa000aaaaa000bbaabbaabbaabbaabfaabfaabfaabfaaffff5500ffff5500,0xa0a00000a0a0000fa000000fa000000dd00dd00dd00dd00ff888888ff888888f8f8f0f0f8f8f0f0fffff8f8fffff8f8a2aaa0aaa2aaa0aa0000fc000000fc00,0xfffcccccfffcccccf0f0fcfcf0f0fcfcfffcf0f0fffcf0f0ffccfcccffccfccc0088aaaa0088aaaafff5f0f0fff5f0f0f8f8fafaf8f8fafa7700550077005500,0xf020f020f070f070cfcccfcccfcccfcc5500000055000000ffaa0000ffaa00006666666666666666f5f0f0f0f5f0f0f0ddccccccddcccccc3330000033300000,0xfc00fc00fc00fc02222ff222222ff22303030c0303030c0ffffc0c0ffff8080ffc0ffc0ff80ff80ff30ff30ba30ba30c0d5c0d5808080803f2a3f2a2a2a2a2a,0x50705070507050703f3f3f3f3f3f2a2a3030303070707070303030ba303030ba00003f2a00003f2affff3f2affff3f2af5f5c4c4f5f5c4c4fa50fa50fa50fa50,0xd5d5d5c0d5d5d5c03f3f3f2a3f3f3f2aff40ff40ff40ff40ffffffff8080808022222aaa22222aaaf0f0f000f0f0a000333333cc333333cc00003f0000003f00,0xeaea0000eaeac0c0eaeac0c0eaeaffccaa88ffccaa880c8c0c8c0c8c0c8ccccc8800cccc8800f0f0a000f0f0a000ffffffff0000a0a0ffffd0d0ffffd0d0,0xffff0f00ffff0f00ffffffffaa22aa22ffccffc0ffccffc0a0a08080a0a08080ffccff44ffccff44c0c0c4c4c0c0c4c4ff33aa22ff33aa22008a008a008a008a,0xfcf000f0fcf000f0feaaaaaafeaaaaaafcf8fcf8fcf8fcf8ff00f500ff00f500fd000000fd0000000700ff000700ff00020aaa0a020aaa0acf00cf00cf00cf00,0x2222002222220022f7f7f0f0f7f7f0f0f8f0f8f0f8f0f8f000f8f8f800f8f8f8f8000000f8000000f300ff00f300ff0022aa20aa22aa20aa0000330000003300,0xfffffcf0fffffcf0ccc0c0c0ccc0c0c0aaa8aaa8aaa8aaa8020a020a020a020a22aa000022aa0000ff55f050ff55f050cc00eeaacc00eeaa8888aa888888aa88,0xeeeeee00eeeeeea0a0aaaaa0a0aaaaaaa00000aaa00000f0fff0f0f0fff0f03333cccc3333ccccf8faf8faf8faf8fa0f0300000f030000aa220000aa220000,0xc0c0ccccc0c0cccca2a2a2a2a2a2a2a2ff00aa00ff00aa000c0c00000c0c0000fffcfffcfffcfffc5454545454545454aa880000aa8800002200220022002200,0xc02ac02ac02ac02affffff33ffaaff22f0f0b030f0f0b030aeaeaeaeaeaeaeae0c0ccccc0c0ccccc0f00ff000f00ff00e2e2e2e2e2e2e2e2f0ccfcccf0ccfccc,0xff3fff3faa2aaa2a2020f0202020f0200a0a0a2a0a0a0a2afafafa2afafafa2a8a8a8aaa8a8a8aaaf0f0f0ccf0f0f0cc0f0f0fcc0f0f0fccf02af02af02af02a,0x2e2e2e2e2e2e2e2ef0f0f080f0f0f080556a556a556a556affffffff2a2a2aaaf5f5d5d5a0a08080ff0aff2aff0aff2af0a0f020f0a0f020f0f0c0c0f0f0d0d0,0xffffeeccffffeeccffffeac0ffffeac00000c4c40000c4c43b3b3b003b3b3b005f5f5f5f0a0a0a0addddd0d0ddddd0d0ddddd000ddddd0000000ff220000ff22,0xffff3333aaaa22223f3f3f3f002a002a3333333300220022332a332a332a332a0f0a3f2a0f0a3f2a0f2a0f2a0f2a0f2affaa3f2affaa3f2a55ff44cc55ff44cc,0xd5d5d5d5d580d5802a2a2a2a7a7a7a7affccffccaa88aa88ffffffffeeeeeeee3f3f3f3f00002a2affffffff0a0a2a2af0f0c0c0f5f5c4c4ffff3f3faaaa2a2a,0xf000f0c0f000f0c0f000f030f000f0300fff0ccc0fff0cccf3c0f3c0f3c0f3c0ffffff33ffffaa220000f0300000f030d5d5d5d5d5d580802a2a2a2a7f2a7f2a,0xc000c050d050d00a0a2aaa0a0a2aaa00aa2aaa00aa2aaaaaaa002aaaaa002ac0c0c0c0d5c0d5c0cccccc00cccc88003f3f3f003f3f2a00fffffcccfffffccc,0xa0a0f0a0a0a0f0a0eaeaeaaaeaeaeaaa202020aa202020aacccccc44cccccc440f0f0ff00f0f0ff0ffffff0fffffaa0a0aaa2aaa0aaa2aaa0000ccc00000ccc0,0x5a5a5a5a5a5a5a5a0000d0d00000d0d0000000ee000000eeaaaaaa22aaaaaa2250504040505040400f0f0faa0f0f0faaf0e0f0e0f0e0f0e0ffff4040ffff4040,0x3f3f2a003f3f2a00000050f0000050f050dc50dc50dc50dcffffff0affffff0affffc4c4ffffc4c4ffc4ffc4ffc4ffc4faeafaeafaeafaeafafafa00fafafa00,0xf3f3f300f3f3f3000000303000003030eaaaeaaaeaaaeaaacccc0088cccc00880000ffea0000ffeacfcfcfcfcececece3333220033332200cfcf8a00cfcf8a00,0x5555555550005000ffffaa22ffffaa22ffffffffaa80aa80cfcfcfcccfcfcfcc0f0f0f0a0f0f0f0a3333332233333322aaaa0aaaaaaa0aaa3030ff303030ff30,0xffff00f0ffff00f00000888800008888aaaaaaa0aaaaaaa05555505055555050ffffaa0affffaa0a5050500050505000ffffeaeaffffeaeaffffffffaaaa00aa,0xfdf50000fdf50000fff0f5f0fff0f5f0fafa0000fafa0000a2aaaaaaa2aaaaaa0303ff000303ff00fffc00fcfffc00fc03cccccc03cccccc5550555055505550,0x2aa02aa02aa02aaa800a800a800a800fcfc5454fcfc5454a8a80000a8a80000eeeecccceeeecccc00aa22aa00aa22aaaaff0000aaff0000aaaaa0aaaaaaa0aa,0xf000c000f000c0033cc00cc33cc00ccfcccffccfcccffcc00cc0ccc00cc0ccc33cc33cc33cc33cccf0fcc00cf0fcc00fffcff00fffcff00fffffc00fffffc00,0xf4f4f4f4f4f4f4f4dd88dd88dd88dd888800880088008800f800f800f800f8000c0000000c00000033003000330030008800aa008800aa00cf00cc00cf00cc00,0xfff05550fff05550ffcc5544ffcc5544ffddccccffddcccc33110000331100002222aaaa2222aaaa00fafafa00fafafaff444444ff444444bb000000bb000000,0xaeeeaeeeaeeeaeeeffc0c0c0ffc0c0c0f300f300f300f3000c000c000c000c00cc00cccccc00ccccccffccccccffccccff33f030ff33f0300022aaaa0022aaaa,0xff03fc00ff03fc00f0f0fc00f0f0fc00f0f00c00f0f00c00030003050705070c0c0c0ffc0c0c0ea7f7f7f7f2a2a2a2a3c3c3ccc3c3c3cccffc0ffccffc0ffcc,0xfaf0eac0faf0eac0ffffba30ffffba303f3f3f3f20202020dddddddd88888888fff0ff80fff0ff80fffffffff020f020ffffffff0a8a0a8ac0c0c0c0c0d0c0d0,0xc0c0c0c0ccccc4c43333333300002222f0f05000f0f05000ffffc0c0ffffc4c4f0f0c0c0f0f08080cccc0000cccc4444c0c0c0eac0c0c0eaffaac080ffaac080,0xf0c0f0c0f080f080f5d5f5d5a080a0800f0f0fff0a0a0aaaf0f0f000a0a0a000f0f0d0d0f0f0d0d0ffc000c0ffc000c07f7f7f007f7f7f00000000cc000044cc,0x90909090909090900070007000700070ffffffffc0c0c000f0a0f080f0a0f080b0a0b0a0b0a0b0a00000c0c00000d0d0ffffc0c0ffffd0d00f3f0f3f0a2a0a2a,0xffffc8c8ffffc8c83333333320202020cccccccc80808080cccc8080cccc8080cc80cc80cc80cc80f222f222f222f2222f002f002f002f007777770077777700,0xffffffff00002a2ac0c0d0d0c0c0d0d00000baba0000babaffffffff008a008affff0f0faaaa0a0acccccccc008800883032303230323032f5f5f500f5f5f500,0x555544445555444433333330333333300f0f0f0c0f0f0f0cff0fff0faa0aaa0a00f000f000a000a0a080a080a080a08000cc00cc44cc44cc00cc00cc00880088,0x44004400440044c8c8c888c8c8c888a0a0a0aaa0a0a0aaa0a0a0f0a0a0a0f0eeeeeeaaeeeeeeaafabafabafabafabaffffffff22aa22aaff8aff8aff8aff8a,0x44444444afaaafaaafaaafaacc0ccc0ccc0ccc0cff0cff0cff0cff0cc0c08080c0c08080aaaafafaaaaafafaffbaffbaffbaffbadcdcdcdcdcdcdcdc,0x200ff000200ff00fd00ff00fd00ff00fd005500fd005500ff000700ff00070003f0f0f003f0f0f03000300030003000a888a888a888a888aa0aaa0aaa0aaa0a,0x300fc000300fc00ff03fc00ff03fc0003ff00fc03ff00fcfc300000fc300000a800ff00a800ff00fc00fe00fc00fe005700ff005700ff00f700f500f700f500,0xf8f800f8f8f800f80700000007000000fff8f8f8fff8f8f8f8ff0000f8ff000007ff000007ff0000ec00ee00ec00ee007700750077007500020aeeaa020aeeaa,0xfffff0fafffff0faf2f2f0f0f2f2f0f0fdf00000fdf00000ff020202ff020202020200000202000077707070777070708f8888888f888888f8f00000f8f00000,0x55aaffaa55aaffaa00a8fcfc00a8fcfcfc540000fc540000fcfe0000fcfe0000faf00000faf0000008080a0a08080a0afa505050fa5050502222202022222020,0xfe00fe00fe00fe0055ffaaaa55ffaaaafcf05450fcf054500c0c0e0e0c0c0e0efcfcfefefcfcfefefa00f000fa00f0003232303032323030ee00cc00ee00cc00,0xf0f0c000f0f0c00ff03ff00ff03ff00a8a8aaaaa8a8aaaa00fc000000fc00000303fcfc0303fcfc03fc03fc03fc03fc5757000057570000fefe0000fefe0000,0xf300f000f300f000a2a2a0a0a2a2a0a0ee00ff00ee00ff00f1f1f0f0f1f1f0f03300cccc3300ccccfcffccccfcffccccf8fa0000f8fa0000fefaaaaafefaaaaa,0x222a2a2a222a2a2aececeeeeececeeeeaa88a888aa88a888cc00c000cc00c00088888a8a88888a8af0f3f0f0f0f3f0f0aa88aaaaaa88aaaacc33ff00cc33ff00,0xfa00fa00fa00fa00c8c8fafac8c8fafabbbb0000bbbb0000eeee00eeeeee00eeee44ee44ee44ee440700070007000700000c0c0c000c0c0c5500770055007700,0xfcfefcfefcfefcfecc88ffaacc88ffaa3322000033220000fca8fca8fca8fca8aa00a000aa00a000aa008800aa008800eecc0000eecc0000ddccddccddccddcc,0xf0005000f0005003300110033001100fcfca8a8fcfca8a8aa00aaaaaa00aaaa7733550077335500fdfcfdfcfdfcfdfcff55cc44ff55cc44fc54fc54fc54fc54,0xa2aaa2aaa2aaa2aafc00fcfcfc00fcfcfefefefefefefefe8888cccc8888ccccddddccccddddcccc00ccaaee00ccaaee0c0caeae0c0caeaeffccddccffccddcc,0xccff0000ccff0000ff33cc00ff33cc0033ff00cc33ff00cc8800aaaa8800aaaaa8a0a8a0a8a0a8a00c0cff0c0c0cff0c0808aaaa0808aaaaf3ff0000f3ff0000,0x88cccccc88cccccc00aa0aaa00aa0aaaccc0fff0ccc0fff000330000003300001111000011110000bbbbaaaabbbbaaaaff003300ff003300fc00f000fc00f000,0xf3f0f3f0f3f0f3f0bb00bb00bb00bb0088880000888800000808080808080808fcfcf0fcfcfcf0fc00000f0000000f000000aa000000aa00eeaaaaaaeeaaaaaa,0xffff3a2affff3a2a0f0a0fea0f0a0fea002a002a552a552a00000c0c00000c0ceeee2222eeee22220ccccccc0ccccccc0fff00000fff00000eeeeeee0eeeeeee,0xf000c050f050d0f0f000c0f0f050d005d505d500800080cfcf8aaacfcf8aaaffffff3fffaaff2aff00ff3fff00ff2ad5d5d5d5d080d0805a5a7a7a5a5a7a7a,0xf0f0d000f0f0d000cfcacfcacfcacfca0a0a0aea0a0a0aeaf0f0f030f0f0b030303030f0303070f03f3f3fcc3f3f3fccf0f0f030f0f0f020f0f0f030f0a0f020,0xfa0afa2afa0afa2a3f3f3fc03f3f3fc0faaafa2afaaafa2a00ff3fc000ff3fc055d555d5008000800030f0300030f03000c000c055c055c0002aff2a002aff2a,0x7777700077777000fffffffff080f0800f7f0f7f0a2a0a2a8f8f8f008f8f8f00c5d5c5d5c080c0803a3a3aaa3a3a3aaac0c0c030c0c0c030fa0aea2afa0aea2a,0xf0f040c0f0f040c0cecece0acecece0acccccc08cccccc08f0f0f040f0f0f040b0b0b000b0b0b000f2f2f222f2f2f222d0d0d000d0d0d000f0f0f010f0f0f010,0x55ff40c055ff40c00000eac00000eac01030103010301030303070f0303070f00c0c4ccc0c0c4cccf0f0e0c0f0f0e0c0000040c0000040c050f040c050f040c0,0xf8a0f8a0f8a0f8a3f2a3f2a3b2a3b2a3f2a3f2a2f2a2f2a3f2a3f2a7f2a7f2a3f7f3f7f2a2a2a2a7f2a7f2a7f2a7f2afaf0ba30faf0ba30aa00eac0aa00eac0,0xd5d58080d5d58080ffffff0fffaaff0a000a002a000a002af0fac0eaf0fac0ea00aa008855ff44ccc0c0c0c0f0d0f0d0f0fac0c8f0fac0c8ffffc0c8ffffc0c8,0xffff00ccaaaa0088c0c0c0c0d5d580803f3f3f3f7a7a7a7afffff3c0fffff3c0d5d5c4c4d5d5c4c4d5c4d5c4d5c4d5c430303a3a30303a3a555500aa555500aa,0xffffff33ffffff2200ff00cc00ff008800ff00cc55ff44ccff00ff33aa00aa2200ff00cc00aa00880000f3c00000f3c0082a082a082a082a0000ff330000aa22,0xd0d0d0d0808080800000ff800000ff80ffffff80ffffff803333330033332200ffffffccffffeeccc0c0c000c0c08000cccccc00dddddd000000ff330000ff22,0xffffffc0ffffeac0aaaa80aaaaaa80aa00f030f000f030f0f0f03000f0f03000aaaaffeaaaaaffeaffffd5d5ffff80800000d5d500008080ffffd500ffffd500,0xa222a000a222a0f0c0fcc0f0c0fccaaaa0a2aaaaa0a2acfcfcf00cfcf8a00fcfcfc0cfcfcfc0c2a2a002a2a2a002a00aa002a00aa002affaaffeaffaaffea,0xaaaa222aaaaa222a333033f0333033f0333f3300333f3300ccccc444ccccc4440000c0c00000c4c4a0aa80aaa0aa80aaaa0aaa2aaa0aaa2a00fa00ea00fa00ea,0xffa0ff80ffa0ff800ff00fc00ff00fc05a6a5a6a5a6a5a6affffffffa0a0a000555555cc555555ccccccccf0ccccccf0333333f0333333f03f3f3f003b3b3b00,0x8f008f008f008f008080ff808080ff805a5a5aaa5a5a5aaac0c0c0d0c0c0c0d0555550f0555550f0ccc0cc00ccc0cc00aaa0aa80aaa0aa805a5a6a6a5a5a6a6a,0xffff0f0fffff0808ffffffff00008888ffffffff00880088ffff0088ffff00880000ff880000ff88ffffff88ffffff880000707000007070ffff7070ffff7070,0xbfbfbf00bfbfbf002f222f222f222f22ddd0ddd0ddd0ddd0d000d000d000d000eeeee000eeeee000002e002e002e002ef888f888f888f8887722772277227722,0xace0ace0ace0acef5c4f5c4f5c4f5c4ffffceceffffcece000000fa000000fafa32fa32fa32fa32cf80cf80cf80cf80f4f4f444f4f4f444bbbbb000bbbbb000,0xb030b030b030b030dcdcdc50dcdcdc505050d0d05050d0d0afaf8c8cafaf8c8caf8caf8caf8caf8caf80af80af80af8000dc00dc00dc00dcfff5ffc4fff5ffc4,0x3030307030303070332233aa332233aa33223f2a33223f2acfcfcf8acfcfcf8affaacc88ffaacc88cfcecfcecfcecfcec0c08000c0c08000ffff44ccffff44cc,0xc0c0c0c0ccc4ccc4c0c0c0c000800080fcfcfc54fcfcfc54cfcf008acfcf008a3f3f002a3f3f002a0000f0fa0000f0fa0000ccee0000ccee3030302030303020,0xf5f0d5c0f5f0d5c0aaff88ccaaff88cc0022002a0022002affff008affff008a0000f0f00000a0a00000cccc00008888ffffff55ffffaa000088008844cc44cc,0xcc00ee00cc00ee333f222a333f222aff33ff22ff33ff2200cf008a00cf008aff3fff2aff3fff2aff3faa2aff3faa2a003f002a003f002affc0aa80ffc0aa80,0xffccffccff88ff88003000ba003000ba00c000ea00c000eacccccccc00008888c0c0c0c0000080800f00af000f00af003030323230303232c0c0c8c8c0c0c8c8,0xff30ff30aa20aa20ffffff0cffffff0c000000fc000000fc3030303020202020aaaaeaeaaaaaeaeaaaeaaaeaaaeaaaeaffffffffeaaaeaaaf0f0f0f0b0b0b0b0,0xf0fc0000f0fcf0c0f0c0a080a080000030f0000030f0f0f0f0f0f0f0a0a0ffffcf00ffffcf0020aa20aa20aa20aaefaaefaaefaaefaa00cf00cf008a008a,0x333f333f222a222affff0cccffff0ccc00c000c000d000d0ffc0ffc0ffd0ffd00f0f3f3f0a0a2a2af0f0c0c0a0a08080f0ffc0ccf0ffc0cc0000c0f00000c0f0,0xcccc0ccccccc0cccffccff0cffccff0c33333f3f22222a2a2a222a222a222a22ccccccfcccccccfcffffcc0cffffcc0c0000333000003330eeeaeeeaeeeaeeea,0xffffffffaa88aa88ffffaa88ffffaa88ffffffff80aa80aa3030f0303030f030cccccc00cccccc44ffffff0fffffff0affc0ffc0ffc4ffc4000000f0000050f0,0x3222322232223222c888c888c888c888ffffffffaaaa2222ffaaff22ffaaff22ffffffffaaaa8888ffaaff88ffaaff885050707050507070ffffffff88aa88aa,0xffffffff222a222accccc888ccccc8885040504050405040ffffffff0a2a0a2abababa30bababa30bababa00bababa00aaaa8a8aaaaa8a8affffffff2aaa2aaa,0xf0f0f0f08080808f0f0f0f080808080888888aa888888aaafafafaaafafafaabbbbbbaabbbbbbaa444444cc444444ccffffffff22222a2aff22ff2aff22ff2a,0xffff0050ffff0050008c008c008c008caf00af00af00af00ffc8ffc8ffc8ffc85f5f5f005f5f5f00f5a0f5a0f5a0f5a0ecececececececec0000444400004444,0xcccccccccc88cc88ccccccccc8c8c8c80000f0000000f00000f0005000f0005000cc008800cc0088753075307530753030ba30ba30ba30ba0000ffff000000aa,0xffff0aaaffff0aaa0000faaa0000faaa5555004455550044aaaa0088aaaa00880000aaee0000aaeea0e0a0e0a0e0a0e000ba00ba00ba00baaaaaeeeeaaaaeeee,0x28aaaaa028aaaaa0202aa020202aa02fdf85500fdf855000606eeee0606eeee03f0fcf003f0fcf02a0a2a0a2a0a2a0aaaaaaafaaaaaaafa5555500055555000,0xc003f000c003f0003fcfcfc03fcfcfc03fcff0003fcff00fc000300fc00030003f000f003f000f003fffc0003fffc0003fc00fc03fc00fc03fffcfc03fffcfc,0xf8f00000f8f0f8f8fff8f8f8fff8ff00f800ff00f800fafaaaaafafaaaaaf8f85050f8f85050c3ccccccc3cccccc333c3c3c333c3c3c33cc3ccc33cc3ccc,0xf7f0f0f0f7f0f0f000007700000077000f0808080f080808ff88f888ff88f88888008f0088008f00f700f000f700f000770070007700700077ff70f077ff70f0,0x22ff20f022ff20f00000fdf00000fdf00002020200020202020000000200000002ff000002ff0000fdff0000fdff0000ee444444ee4444447744444477444444,0xa0808080a080808cccecececccececececccccccecccccc20222222202222222220202022202020f0f2f2f2f0f2f2f2f2f0f0f0f2f0f0f0dd00df00dd00df00,0xccaaffaaccaaffaafcfe00aafcfe00aaf3f1f0f0f3f1f0f00f0d0c0c0f0d0c0cfcf40000fcf40000fcf80000fcf8000057ff000057ff0000080a0a0a080a0a0a,0xfc00feaafc00feaa00fca8fc00fca8fcfc005400fc0054005450fcf05450fcf0a8a00000a8a0000032fa30f032fa30f0cd00cf00cd00cf00dd88ffaadd88ffaa,0xcf03cc00cf03cc00570000005700000000a8a8a800a8a8a8ffa8a8a8ffa8a8a8a8000000a8000000a8ff0000a8ff00005656565656565656ddddaaaaddddaaaa,0x303cccc0303cccc03ff00cc03ff00cc03cf00cc03cf00cc00ccfcfc00ccfcfc0030fcfc0030fcfcfccc0000fccc00000300ffcc0300ffcc03cc03cc03cc03cc,0x54fcfcfc54fcfcfcfefcfcfcfefcfcfcfcfcff00fcfcff00ffcfccccffcfccccfffc0300fffc03000300fffc0300fffcfcfffc00fcfffc00fd550000fd550000,0xf0f0f2faf0f0f2faf2faf0f0f2faf0f0f3c0c0c0f3c0c0c0a8aaaaaaa8aaaaaaaa020202aa0202025554545455545454fc545454fc545454fcfefefefcfefefe,0xf000c0c0f000c0cfff0fcfcfff0fcfcf0ffccccf0ffcccc03030c0c03030c0cf3f3fcfcf3f3fcfc77557050775570500000f8fa0000f8faaaaa020aaaaa020a,0xeeaaefaaeeaaefaaecee0000ecee000033ffcccc33ffccccccffff00ccffff000033ff000033ff00f800fa00f800fa009999aaaa9999aaaa0f00cccc0f00cccc,0xfaf8f8f8faf8f8f830323232303232320c0e0e0e0c0e0e0e32303030323030300e0c0c0c0e0c0c0c22aa2aaa22aa2aaaccfff0f0ccfff0f033fff0f033fff0f0,0xeceeeeeeeceeeeee888a8a8a888a8a8a33003f0033003f00eeecececeeecececa2a0a0a0a2a0a0a0f8fafafaf8fafafaf000fc00f000fc00a0a2a2a2a0a2a2a2,0xf2f20000f2f20000ff001100ff0011001100ff001100ff000000ee000000ee00777744447777444477ff000077ff0000f7f70000f7f700008a8888888a888888,0x2020a0a02020a0afdfdccccfdfdccccfdccfdccfdccfdcc32320000323200003737000037370000fdfdf0f0fdfdf0f022ff000022ff00000200020002000200,0x223300002233000033bb00aa33bb00aa33bb000033bb0000fcf4fcf4fcf4fcf433770000337700000302030203020302bb330000bb3300000e0c0e0c0e0c0e0c,0xfcfcf8f8fcfcf8f80303020203030202a2a20000a2a20000ddccffccddccffccf0faf0f0f0faf0f0a8fca8fca8fca8fc7733000077330000f8fcf8fcf8fcf8fc,0xfefe0000fefe00fe00fe00fe00fe5700570057005700a8a8fcfca8a8fcfcf8f8fcfcf8f8fcfcfdfdfcfcfdfdfcfcfcfcf4f4fcfcf4f400ffaaaa00ffaaaa,0x30303000303030000ff00fc00ff00fc5555545455555454ffff0300ffff0300a8aaa8aaa8aaa8aaffff00fcffff00fc0000fffc0000fffc5554555455545554,0xa8a8a0a0a8a8a0a0fcfff0f0fcfff0f0f3f00000f3f00000775500007755000000000f0c00000f0c0000aa880000aa88000022aa000022aafcfffcfcfcfffcfc,0x333f0000333f00003f330f003f330f00aabbaaaaaabbaaaa0f030f000f030f00ff11ff00ff11ff00ff00ccccff00cccc0f0003000f00030003000f0003000f00,0xcccfcccccccfcccc5f0055005f005500ff33ff30ff33ff30cccccfcccccccfcc3f3300003f330000cfcc0000cfcc00005f5500005f550000eceeeceeeceeecee,0xf5f50000f5f500000a000a000a000a00dddd0000dddd00000000222200002222f2f2f2f2f2f2f2f2fcf0fcfcfcf0fcfcfcfcfcf0fcfcfcf0ccc0ccccccc0cccc,0xff000f00ff000f0000f0000000f0000f5f5f0f0f5f5f0f000aa000000aa00004444cccc4444cccc55ff000055ff0000faf0faf0faf0faf0eecceecceecceecc,0xf0aff2a0f0aaf2aff55ff00ff55ff00ff00ff0cff00ff0cc0c0f0f0c0c0f0f0eeeeaaaaeeeeaaaa3f3f00003f3f0000c0c00000c0c000003c3c3c3c3c3c3c3c,0xffffd500ffff800020f020f070f070f0f020faaaf020faaacfcfcaeacfcfcaea0f0f0a2a0f0f0a2afff5ffd5aaa0aa800020002050705070cfdfcfdf8a8a8a8a,0x5060506050605060c5d5c5d580808080ff55ffd5ff00ff80005500d500000080ffaaff2aaaaaaa2aa020a020f070f070f5d5f5d5f080f080f0f02020f0f07070,0xafa0af80afa0af80efefefc0efefefc0f5f5f5f5a0a0a0a0fa0afa3afa0afa3adddddd00dddd88000ddd0ddd088808882fd02fd02fd02fd0eeeeeec0eeeeeec0,0x3f303f103f303f103f3f2aaa3f3f2aaaffd5ff80ffd5ff802020707020207070cccccc44cccc8800ff55ffddaa00eecc2a2a2a2a0a2a0a2ad5d5d580d5d5d580,0xffff003faaaa002a0000ffc00000aa800000003f0000002affffffc0aaaaaa802a002a007f007f00d500d50080008000d5d5d5d5c4c4c4c42a2a2a2a22222a2a,0xffffd5d5aaaa808055557f7f00002a2ac0ffc000c0ffc000ffffff3fffffaa2a0000ff3f0000aa2affff00c0aaaa0080ffff003fffff002affffffc0ffffaa80,0xff003f00aa002aff00ffc0aa00aa805555d5d500008080ffffffc0ffaaff8000ff00c055ff40c0ff00ff3faa00aa2a00ff00c000aa008000ff3fff00aa2aaa,0xff003f00ff002a0000ff3f0000ff2affffff3fffffff2a3f3f3f007f7f7f0000ff00c000ff00800000ffc00000ff80ffffffc0ffffff80ff00ffc0aa00eac0,0xc0000040c00000ffc00000eac00030003010301030ffffffc0eaeaeac0c0c0c0ff808080aac0c0c0c0d580d580c0c0c000d5d5d5003f3f3f002a2a2a00,0xf000c050f040c0fff0ffc0faf0eac00fff3fff0aaa2aaa5f5f7f7f0a0a2a2a00f000c055f544c4f0f0f030f0f0a0205f7f5f7f0a2a0a2affffff30ffffba30,0x3333330333332202cccccc0ccccc8808ddd5ddd588808880fffff555aaaaa00055555fff00000aaaf3f3f333f2f2f2223f3f3f002f2f2f00c0c0c000d0d0d000,0xc0c0c0f0c0c0d0f0f0f0f0c0f0f0e0c0f0f000c0f0f040c05f5f5fff0a0a0aaac0c0c000d0d0d050cfcfcf0fcecece0acccccc0ccccccc080000ffc00000ffc4,0xbfaabf80bfaabf80aaeaaac0aaeaaac0ffffffffaaaa002aa0a0f0e0a0a0f0e0ffffffffaaaaaa80f0f0d050f0f0d050cccccc0ccccc8c0c0c0c0ccc0c0c4ccc,0x555555c0555555c0ffffffff00aa002af0a0f0e0f0a0f0e0ffffffff00aa2aaa555540c0555540c00f0a0f000f0a0f00aaaabf80aaaabf8055556a6a55556a6a,0xffff2aaaffff2aaaddddd050ddddd050eeeaeec0eeeaeec0ffffffff0aaa2aaaafa0bf80afa0bf80afa08f80afa08f8020202aaa20202aaaaaaaaac0aaaaaac0,0xfff0ff70fff0ff7000f0008000f00080fff08880fff08880ff77f070ff77f070f0f00080f0f00080ff88f080ff88f0807070ff707070ff706060606060606060,0x8888800088888000d080d080d080d08080d080d080d080d000d800d800d800d8ff72ff72ff72ff72ff66ff66ff66ff66ffffff00ffff88000fff0fff08880888,0xffe00000ffe000002e2e00002e2effff2e2effff2e2eff2eff2eff2eff2e8080f0808080f080808080f0808080f0ff77ff70ff77ff707777777770007000,0x2f2f2f002f2f2f00ffffffffd000d000ffffd000ffffd0000e0e0eee0e0e0eee101010f0101010f0eeeeee0eeeeeee0efffff010fffff010e0e0e000e0e0e000,0xdddd00d0dddd00d0ddddddddd000d000f0f000d0f0f000d000dd00d000dd00d00000fff20000fff23f223f223f223f22d0d000d0d0d000d0d0d0ffd0d0d0ffd0,0x3f203f203f203f20b3b3b300b3b3b300404040f0404040f0444444f4444444f4fff0ff40fff0ff40202020f0202020f0ffddffd0ffddffd0222222f2222222f2,0xfa00c800fa00c8fafafa32fafafa32fafa00c8fafa00c800ff00c800ff00c88484848484848484ffcca080ffcca080cfcf8080cfcf8080ffa0cc80ffa0cc80,0xf5f500c4f5f500c400f500c400f500c400ff00c400ff00c40000ffc40000ffc4ffffffc4ffffffc43b3b3b3b2a2a2a2a3b3b2a2a3b3b2a2a323232fa323232fa,0x505050dc505050dcafaf008cafaf008cafaf8c00afaf8c007a7a7a7a7a7a7a7acccccc40cccccc4000af008c00af008cfafafa0afafafa0a0a0a0ace0a0a0ace,0xf0a0c080f0a0c080f0f0c080f0f0c080eeccae0ceeccae0c000055aa000055aa4488448844884488cccc8c0ccccc8c0cc0c0d0f0c0c0d0f0afafa000afafa000,0xc0ea0000c0eaffddffddeecceeccffff0f0fffff000acfcfcfcfccceccce0c0c0cae0c0c0cae0faf0c8c0faf0c8c0f8c0f8c0f8c0f8cf0f0c040f0f0c040,0x5500d5c05500d5c0aaff80c0aaff80c00000d5c00000d5c0ffffd5c0ffffd5c0a0f080c0a0f080c0f0f080c0f0f080c0000030ba000030baffff002affff002a,0xf0c0f040f0c0f040003000b0003000b0f0c0f080f0c0f080ff30ff70ff30ff7000c050d000c050d00fcf0a8a0fcf0a8a0f3f0a2a0f3f0a2af0c0a080f0c0a080,0xfffcff54fffcff54ff00ff2aff00ff2acfcfcfcfcccccecec0c0c0c0f0f0d0d03f003f2a3f003f2accc0cc40ccc0cc40fcf0dc50fcf0dc50fcccf444fcccf444,0xff00ff00bf00bf00ff00ff00ff40ff403fff3fff2aaa2aaa3f3f3f3f2e2e2e2e0000222a0000222affff5555f0005000ffffffff00008a8a000c00ae000c00ae,0xffff00ccffff0088f030f030f070f070ffffff33aaaaaa220fcf0fcf0a8a0a8af030f030a020a020f0c0f0c0f5c4f5c4cfcfcfcfcf8acf8affff0000ffff4040,0xffffff0faaaaaa0a000000f0000000a0ccccc0c0ddddd0d0ccc0ccc0ddd0ddd0eaeaeaeafafafafaff30ff30ff70ff700000c0c05050d0d00fcf0fcf0ace0ace,0xf0505050f0333333ff222222aaf0f0f000f5f5f500ffffcfcfffffceceeaeaeaeaeeeeeeee0000fff00000ffa0ccc0ccc0cc80cc80ffff0fffaaaa0aaa,0x6a6a6a6a6a6a6a6a00ff008000ff0080fff0ff00fff0ff50ffccff00ffccff4430303030302030203030303030703070ffff00ccffff44ccf030f030b030b030,0xf0d0f0d0f0d0f0d0ffffaa80ffffaa80555555554000400000002aaa00002aaaaaaa8000aaaa8000ffffff40ffffff4000ff002a00ff002a000000ea000000ea,0xababab00ababab00ffffffffaaaa2a2affffffffff00c000ffaaeaaaffaaeaaaff55ff40ff55ff40ffffffffaa2aaa2affffaa2affffaa2a5555554055555540,0xffffffffaa20aa20ffffaa20ffffaa2000ff008a00ff008a000000ba000000baaeaeae0caeaeae0caeaeae00aeaeae00020202aa020202aa545454fc545454fc,0xf0f0a020f0f0a020554455cc554455cc5544f5c45544f5c400220a2a00220a2affffffffa080a080f0f0a080f0f0a080eeaace0aeeaace0affffffff20aa20aa,0x55f544c455f544c4ff50ff70ff50ff70bbaa3b0abbaa3b0affffffffaaaa0088ffff0a8affff0a8a0000faba0000faba55dd50d055dd50d055d055d055d055d0,0xfaaaf222faaaf222005000d0005000d0ff50ffd0ff50ffd0ffffffff00aa0088fffffffff000c000faaaeaaafaaaeaaaff50ff40ff50ff40ffffffffa0a08080,0xeeeeeaaaeeeeeaaa88888ccc88888ccc3333322233333222ffffffffaaaaa00044444ccc44444ccccccc0888cccc0888afaa2f22afaa2f225550ddd05550ddd0,0xcccc888ccccc888cffffffff0000aaa0555055f0555055f0aaaa8880aaaa8880ffff222affff222a88888aaa88888aaaaaaaa222aaaaa222aaaaa888aaaaa888,0xffffffffaaaa0aaa0f0f00f00f0f00f0aa88aa80aa88aa80aaaa8088aaaa8088ffffffffaaaaaa0a3333220233332202cccc8808cccc8808aaaa888aaaaa888a,0xf080f080f080f0800f800f800f800f83232322232323222d0d0d050d0d0d050ffffffff222222aa303030b0303030b0333333aa333333aa555555f0555555f0,0x72727272727272720000ffff0000888800ff00ff00880088ff00ff0088008800ff00ff88ff00ff88f0f07070f0f070700f0f08080f0f080880f080f080f080f0,0xe4e4e4e4e4e4e4e44e4e4e4e4e4e4e4e88888800888888008f888f888f888f8800800080008000807770777077707770b8b8b8b8b8b8b8b8d8d8d8d8d8d8d8d8,0xeee0eee0eee0eee0ffff00eeffff00eef010f010f010f0100000e0e00000e0e0ffffe0e0ffffe0e000e000e000e000e0ffe0ffe0ffe0ffe044ee44ee44ee44ee,0xf040f040f040f0400000b0b00000b0b0ffffb0b0ffffb0b000b000b000b000b0ffb0ffb0ffb0ffb0fff2fff2fff2fff2eeeee0e0eeeee0e0e0eee0eee0eee0ee,0xff00ff44ff00ff44f0f0b0b0f0f0b0b000ff004400ff0044f0f04040f0f04040ffffbb00ffffbb00ffff0044ffff0044f0b0f0b0f0b0f0b00000ff440000ff44,0xff4cff4cff4cff4c4444ff444444ff444444440044444400bbbbb0b0bbbbb0b04f444f444f444f44bbb0bbb0bbb0bbb0f444f444f444f4447474747474747474,0xff00a000ff00a0333320203333202080cc80cc80cc80ccffff00a0ffff00a00000ffa00000ffa0ffffffa0ffffffa03320332033203320ffff4c4cffff4c4c,0xa0a0ffa0a0a0ffa05f5f4c4c5f5f4c4cb3a0b3a0b3a0b3a0a0eca0eca0eca0ec5f4c5f4c5f4c5f4ceca0eca0eca0eca00000ffff0000a0a0ff00ffa0ff00ffa0,0xffffaf00ffffaf0040cc40cc40cc40cc0000ff500000ff50ffdcffdcffdcffdcffff8c8cffff8c8cff8cff8cff8cff8cfafac8c8fafac8c8fac8fac8fac8fac8,0xf0f0f0f0a000a0003333333322002200cccccccc880088005050ff505050ff507350735073507350dc50dc50dc50dc50ff00ff50ff00ff5000ff005000ff0050,0xffaaf0a0ffaaf0a00000f0a00000f0a0fffff0a0fffff0a0ffffcc88ffffcc883070307030703070f3a2f3a2f3a2f3a2ffaa5500ffaa55000000ffff0000aa00,0xf0f0f0f000a000af0f0f0f000a000a0f0f000a0f0f000a033330022333300220000f0500000f050fcdcfcdcfcdcfcdc30b030b030b030b0f0f00050f0f00050,0x33ff22aa33ff22aaffffbabaffffbabaf3f3a2a2f3f3a2a20000a0f00000a0f0ffff88ccffff88cc70307030703070300cae0cae0cae0caeff55aa00ff55aa00,0x3030202030302020f0ffa0aaf0ffa0aa00f000a000f000a0fff0aaa0fff0aaa00fff0aaa0fff0aaaffccff88ffccff883030707030307070ccff88aaccff88aa,0xf000f0a0f000f0a000f000fa00f000fa3030b0b03030b0b0f000f050f000f050003300220033002200cc44cc00cc44cccfcfcececfcfcecefff0ffa0fff0ffa0,0xf00afaa0f00afaa000000a0000000a0f000faaaf000faaa3300bbaa3300bbaa00008a8a00008a8a0f0f0f0f00000a0af0f0f0f00000a0a000ff00ff000000aa,0xfff0fff0aaa0aaa0ffff0000ffff44440000ffff0000eeeef0f0f0f0e0e0e0e0ffffffffbabababaf3f3f3f3a2a2a2a2fcfcfcfca8a8a8a80000000040404040,0x3333333333223322cccccccc8c8c8c8c0000ffff0000fafa3333333332323232fffff0f0ffffa0a0fff0fff0ffa0ffa00c0c0c0c4c4c4c4cfffff0f0aaaaa0a0,0xffa8ffa8ffa8ffa8ffffffffc000c000ff00ffffff00ffaacccccccccccc8888ffff0000ffff5500f0f0f0f0a0f0a0f0cccccccc88cc88cc0f0f0f0f0f0a0f0a,0xffffa2a2ffffa2a2ffa2ffa2ffa2ffa20000aeae0000aeae00ae00ae00ae00aeffff5454ffff5454ff54ff54ff54ff54ffffffffa8a8a8a8ffffa8a8ffffa8a8,0xaaaa8800aaaa8800ffff22aaffff22aad050d050d050d0500000eeaa0000eeaae0a0e0a0e0a0e0a05510551055105510aa20aa20aa20aa20ffffffffa2a2a2a2,0x70507050705070500000bbaa0000bbaa0f0f000c0f0f000c5054505450545054a0a8a0a8a0a8a0a8ffff5544ffff5544a0b0a0b0a0b0a0b05555440055554400,0xf0003000f0003000aa00ee00aa00eea0a0e0e0a0a0e0e0000f000c000f000c005500440055004400aa008800aa0088ff55ff44ff55ff44ffff88aaffff88aa,0xffffffffaaa0aaa0ffffaaa0ffffaaa00000ffff0000f0003333333330003000ccccccccc000c000fffffaaafffffaaac444c444c444c444ceeeceeeceeeceee,0xffff0030ffff0030aa8aaa8aaa8aaa8affffffffaa0aaa0acc8ccc8ccc8ccc8c0000aafa0000aafa00005550000055500000aaa00000aaa0ffff5550ffff5550,0xeeeeeaeaeeeeeaeaff55ff50ff55ff50ffffffffaaaaa0a0ffaaffa0ffaaffa0eaeeeaeeeaeeeaeeffffffffa0aaa0aaffffa0aaffffa0aa0000afaa0000afaa,0x5555554455555544888888cc888888ccffffffff0000f000aaaafaaaaaaafaaaffffffffaaaa0a0affaaff0affaaff0acccc8c8ccccc8c8c00aa00fa00aa00fa,0xaafaaafaaafaaafafffffffffafafafa5f005f005f005f005050f0505050f0505555555055555550aaaaaaeeaaaaaaee]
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
def s0_t:Tabs:=(s0_C.map (mkCut true s0_Z),[1,2],[0,3])
theorem s0_tp:TabsP true s0_R s0_T s0_t:=mkTabsP (cutsGood s0_Z_ok (by decide)) (by decide+kernel)
def s0_PM:List Nat:=[2,4]
def s0_QM:List Nat:=[1,8]
def s0_C16:=toC16 s0_t.cuts
theorem s0_cfg:DagCfg true s0_R s0_T s0_E s0_t 0 3 4 5 15 s0_PM s0_QM s0_C16:=mkDagCfg s0_B s0_tp (by decide+kernel)
def s0_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s0s:=Packed.states g_in2 g_bank 12
def s0h:=Packed.hints s0_code
def s0_d_2:=s0s 1 [31]
theorem s0_l_2:LevelN true s0_T 2 s0_d_2:=levelStep_fast (nx:=[]) (s0h 0 0 [0]) s0_cfg (LevelN_nil true s0_T 1) rfl (by decide+kernel)
theorem s0_L:LowN true s0_R s0_T 3:=lowSearch s0_B s0_l_2 (by decide+kernel)

def s1_T:Nat:=0x2828282828282828
def s1_R:List Nat:=[0,1,2]
def s1_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5)]
theorem s1_B:baseOK s1_T s1_R s1_E=true:=by decide+kernel
theorem s1_s_0:SliceProp true s1_R s1_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s1_B s0_B s0_L (by decide+kernel)
def s1_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s1_Z_ok:∀ s ∈ s1_Z,SliceProp true s1_R s1_T s:=by
 intro s hs;simp only [s1_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s1_s_0
def s1_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s1_t:Tabs:=(s1_C.map (mkCut true s1_Z),[3,5],[0,1,2,4,6,7])
theorem s1_tp:TabsP true s1_R s1_T s1_t:=mkTabsP (cutsGood s1_Z_ok (by decide+kernel)) (by decide+kernel)
def s1_PM:List Nat:=[8,32]
def s1_QM:List Nat:=[1,2,4,16,64,0x80]
def s1_C16:=toC16 s1_t.cuts
theorem s1_cfg:DagCfg true s1_R s1_T s1_E s1_t 1 63 64 65 0xfff s1_PM s1_QM s1_C16:=mkDagCfg s1_B s1_tp (by decide+kernel)
def s1_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s1s:=Packed.states g_in3 g_bank 12
def s1h:=Packed.hints s1_code
def s1_d_3:=s1s 1 [63]
theorem s1_l_3:LevelN true s1_T 3 s1_d_3:=levelStep_fast (nx:=[]) (s1h 0 1 [0]) s1_cfg (LevelN_nil true s1_T 2) rfl (by decide+kernel)
theorem s1_L:LowN true s1_R s1_T 4:=lowSearch s1_B s1_l_3 (by decide+kernel)

def s2_T:Nat:=0x2e2e2e2e2e2e2e2e
def s2_R:List Nat:=[0,1,2]
def s2_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6)]
theorem s2_B:baseOK s2_T s2_R s2_E=true:=by decide+kernel
def s2_Z:List SliceD:=[]
theorem s2_Z_ok:∀ s ∈ s2_Z,SliceProp true s2_R s2_T s:=fun _ h=>by cases h
def s2_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s2_t:Tabs:=(s2_C.map (mkCut true s2_Z),[1,2,3,5],[0,4,6,7])
theorem s2_tp:TabsP true s2_R s2_T s2_t:=mkTabsP (cutsGood s2_Z_ok (by decide)) (by decide+kernel)
def s2_PM:List Nat:=[2,4,8,32]
def s2_QM:List Nat:=[1,16,64,0x80]
def s2_C16:=toC16 s2_t.cuts
theorem s2_cfg:DagCfg true s2_R s2_T s2_E s2_t 0 15 16 0x1111 0xffff s2_PM s2_QM s2_C16:=mkDagCfg s2_B s2_tp (by decide+kernel)
def s2_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s2s:=Packed.states g_in3 g_bank 12
def s2h:=Packed.hints s2_code
def s2_d_2:=s2s 1 [63]
theorem s2_l_2:LevelN true s2_T 2 s2_d_2:=levelStep_fast (nx:=[]) (s2h 0 0 [0]) s2_cfg (LevelN_nil true s2_T 1) rfl (by decide+kernel)
theorem s2_L:LowN true s2_R s2_T 3:=lowSearch s2_B s2_l_2 (by decide+kernel)

def s3_T:Nat:=0x28c828c828c828c8
def s3_R:List Nat:=[0,1,2,3]
def s3_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,5,13)]
theorem s3_B:baseOK s3_T s3_R s3_E=true:=by decide+kernel
theorem s3_s_0:SliceProp true s3_R s3_T (0xa0a0a0a0a0a0a0a0,3,[1,3],false):=mkSlice (w:=5) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_1:SliceProp true s3_R s3_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s3_B s1_B s1_L (by decide+kernel)
theorem s3_s_2:SliceProp true s3_R s3_T (0xaa00aa00aa00aa00,3,[1,2],false):=mkSlice (w:=9) s3_B s0_B s0_L (by decide+kernel)
theorem s3_s_3:SliceProp true s3_R s3_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s3_B s2_B s2_L (by decide+kernel)
def s3_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,3,[1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false),(0xaa00aa00aa00aa00,3,[1,2],false),(0xcccccccccccccccc,3,[0,2,3],false)]
theorem s3_Z_ok:∀ s ∈ s3_Z,SliceProp true s3_R s3_T s:=by
 intro s hs;simp only [s3_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s3_s_0
 · exact s3_s_1
 · exact s3_s_2
 · exact s3_s_3
def s3_C:=uC [0x60080080004]
def s3_t:Tabs:=(s3_C.map (mkCut true s3_Z),[3,6,7,11,13],[0,1,2,4,5,8,9,10,12,14,15])
theorem s3_tp:TabsP true s3_R s3_T s3_t:=mkTabsP (cutsGood s3_Z_ok (by decide+kernel)) (by decide+kernel)
def s3_PM:List Nat:=[8,64,0x80,0x800,0x2000]
def s3_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x400,0x1000,0x4000,0x8000]
def s3_C16:=toC16 s3_t.cuts
theorem s3_cfg:DagCfg true s3_R s3_T s3_E s3_t 4 0x7ff 0x800 0x100200400801 0x7fffffffffffff s3_PM s3_QM s3_C16:=mkDagCfg s3_B s3_tp (by decide+kernel)
def s3_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (14,4) else (10,4)) else (bif bt v 3 then (8,4) else (4,4))) else (bif bt v 2 then (65541,3) else (6,3))) else (bif bt v 1 then (65544,2) else (65537,2)))
def s3s:=Packed.states g_in4 g_bank 12
def s3h:=Packed.hints s3_code
def s3_d_2:=s3s 1 [0x30006c33e]
theorem s3_l_2:LevelN true s3_T 2 s3_d_2:=levelStep_fast (nx:=[]) (s3h 0 4 [0]) s3_cfg (LevelN_nil true s3_T 1) rfl (by decide+kernel)
def s3_x_2:=toC256 s3_d_2
def s3_d_3:=s3s 11 [0xd8a127459b0c980e651be024e8b602ad4750a8e89348e12760d658003e18e643ac000a3e5]
theorem s3_l_3:LevelN true s3_T 3 s3_d_3:=levelStep_fast (nx:=s3_x_2) (s3h 2 4 [12]) s3_cfg s3_l_2 rfl (by decide+kernel)
def s3_x_3:=toC256 s3_d_3
def s3_d_4:=s3s 16 [0x6c54093a0d64980d6d3c24e3ec3c278ab47d84e4f12682488fbcec002b82940d6cfb80053d]
theorem s3_l_4:LevelN true s3_T 4 s3_d_4:=levelStep_fast (nx:=s3_x_3) (s3h 17 4 [0x1eef4258147ac8e]) s3_cfg s3_l_3 rfl (by decide+kernel)
def s3_x_4:=toC256 s3_d_4
def s3_d_5:=s3s 9 [0x381dec078138060002a0b9f]
theorem s3_l_5:LevelN true s3_T 5 s3_d_5:=levelStep_fast (nx:=s3_x_4) (s3h 15 4 [0x2ad79db0d12a]) s3_cfg s3_l_4 rfl (by decide+kernel)
def s3_x_5:=toC256 s3_d_5
def s3_d_6:=s3s 1 [0x7f]
theorem s3_l_6:LevelN true s3_T 6 s3_d_6:=levelStep_fast (nx:=s3_x_5) (s3h 5 4 [0xaa]) s3_cfg s3_l_5 rfl (by decide+kernel)
theorem s3_L:LowN true s3_R s3_T 7:=lowSearch s3_B s3_l_6 (by decide+kernel)

def s4_T:Nat:=0x1a1a1a1a1a1a1a1a
def s4_R:List Nat:=[0,1,2]
def s4_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,0,4)]
theorem s4_B:baseOK s4_T s4_R s4_E=true:=by decide+kernel
theorem s4_s_0:SliceProp true s4_R s4_T (0x3333333333333333,3,[0,2],false):=mkSlice (w:=0) s4_B s0_B s0_L (by decide+kernel)
def s4_Z:List SliceD:=[(0x3333333333333333,3,[0,2],false)]
theorem s4_Z_ok:∀ s ∈ s4_Z,SliceProp true s4_R s4_T s:=by
 intro s hs;simp only [s4_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s4_s_0
def s4_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s4_t:Tabs:=(s4_C.map (mkCut true s4_Z),[1,3,4],[0,2,5,6,7])
theorem s4_tp:TabsP true s4_R s4_T s4_t:=mkTabsP (cutsGood s4_Z_ok (by decide+kernel)) (by decide+kernel)
def s4_PM:List Nat:=[2,8,16]
def s4_QM:List Nat:=[1,4,32,64,0x80]
def s4_C16:=toC16 s4_t.cuts
theorem s4_cfg:DagCfg true s4_R s4_T s4_E s4_t 1 31 32 0x421 0x7fff s4_PM s4_QM s4_C16:=mkDagCfg s4_B s4_tp (by decide+kernel)
def s4_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s4s:=Packed.states g_in3 g_bank 12
def s4h:=Packed.hints s4_code
def s4_d_3:=s4s 1 [63]
theorem s4_l_3:LevelN true s4_T 3 s4_d_3:=levelStep_fast (nx:=[]) (s4h 0 1 [0]) s4_cfg (LevelN_nil true s4_T 2) rfl (by decide+kernel)
theorem s4_L:LowN true s4_R s4_T 4:=lowSearch s4_B s4_l_3 (by decide+kernel)

def s5_T:Nat:=0x1e1e1e1e1e1e1e1e
def s5_R:List Nat:=[0,1,2]
def s5_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4)]
theorem s5_B:baseOK s5_T s5_R s5_E=true:=by decide+kernel
theorem s5_s_0:SliceProp true s5_R s5_T (0x5555555555555555,3,[1,2],false):=mkSlice (w:=0) s5_B s0_B s0_L (by decide+kernel)
def s5_Z:List SliceD:=[(0x5555555555555555,3,[1,2],false)]
theorem s5_Z_ok:∀ s ∈ s5_Z,SliceProp true s5_R s5_T s:=by
 intro s hs;simp only [s5_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s5_s_0
def s5_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s5_t:Tabs:=(s5_C.map (mkCut true s5_Z),[1,2,3,4],[0,5,6,7])
theorem s5_tp:TabsP true s5_R s5_T s5_t:=mkTabsP (cutsGood s5_Z_ok (by decide+kernel)) (by decide+kernel)
def s5_PM:List Nat:=[2,4,8,16]
def s5_QM:List Nat:=[1,32,64,0x80]
def s5_C16:=toC16 s5_t.cuts
theorem s5_cfg:DagCfg true s5_R s5_T s5_E s5_t 1 15 16 0x1111 0xffff s5_PM s5_QM s5_C16:=mkDagCfg s5_B s5_tp (by decide+kernel)
def s5_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s5s:=Packed.states g_in3 g_bank 12
def s5h:=Packed.hints s5_code
def s5_d_3:=s5s 1 [63]
theorem s5_l_3:LevelN true s5_T 3 s5_d_3:=levelStep_fast (nx:=[]) (s5h 0 1 [0]) s5_cfg (LevelN_nil true s5_T 2) rfl (by decide+kernel)
theorem s5_L:LowN true s5_R s5_T 4:=lowSearch s5_B s5_l_3 (by decide+kernel)

def s6_T:Nat:=0x1aea1aea1aea1aea
def s6_R:List Nat:=[0,1,2,3]
def s6_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,4,12)]
theorem s6_B:baseOK s6_T s6_R s6_E=true:=by decide+kernel
theorem s6_s_0:SliceProp true s6_R s6_T (0x5555555555555555,4,[2,1,3],false):=mkSlice (w:=0) s6_B s1_B s1_L (by decide+kernel)
theorem s6_s_1:SliceProp true s6_R s6_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3],false):=mkSlice (w:=4) s6_B s5_B s5_L (by decide+kernel)
theorem s6_s_2:SliceProp true s6_R s6_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s6_B s4_B s4_L (by decide+kernel)
def s6_Z:List SliceD:=[(0x5555555555555555,4,[2,1,3],false),(0xf0f0f0f0f0f0f0f0,4,[0,1,3],false),(0xff00ff00ff00ff00,4,[0,1,2],false)]
theorem s6_Z_ok:∀ s ∈ s6_Z,SliceProp true s6_R s6_T s:=by
 intro s hs;simp only [s6_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s6_s_0
 · exact s6_s_1
 · exact s6_s_2
def s6_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s6_t:Tabs:=(s6_C.map (mkCut true s6_Z),[1,3,5,6,7,9,11,12],[0,2,4,8,10,13,14,15])
theorem s6_tp:TabsP true s6_R s6_T s6_t:=mkTabsP (cutsGood s6_Z_ok (by decide+kernel)) (by decide+kernel)
def s6_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800,0x1000]
def s6_QM:List Nat:=[1,4,16,0x100,0x400,0x2000,0x4000,0x8000]
def s6_C16:=toC16 s6_t.cuts
theorem s6_cfg:DagCfg true s6_R s6_T s6_E s6_t 3 0xff 0x100 0x101010101010101 0xffffffffffffffff s6_PM s6_QM s6_C16:=mkDagCfg s6_B s6_tp (by decide+kernel)
def s6_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s6s:=Packed.states g_in4 g_bank 12
def s6h:=Packed.hints s6_code
def s6_d_5:=s6s 1 [0x7f]
theorem s6_l_5:LevelN true s6_T 5 s6_d_5:=levelStep_fast (nx:=[]) (s6h 0 3 [0]) s6_cfg (LevelN_nil true s6_T 4) rfl (by decide+kernel)
theorem s6_L:LowN true s6_R s6_T 6:=lowSearch s6_B s6_l_5 (by decide+kernel)

def s7_T:Nat:=0x2c2c2c2c2c2c2c2c
def s7_R:List Nat:=[0,1,2]
def s7_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s7_B:baseOK s7_T s7_R s7_E=true:=by decide+kernel
theorem s7_s_0:SliceProp true s7_R s7_T (0xaaaaaaaaaaaaaaaa,3,[1,2],false):=mkSlice (w:=1) s7_B s0_B s0_L (by decide+kernel)
def s7_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2],false)]
theorem s7_Z_ok:∀ s ∈ s7_Z,SliceProp true s7_R s7_T s:=by
 intro s hs;simp only [s7_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s7_s_0
def s7_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s7_t:Tabs:=(s7_C.map (mkCut true s7_Z),[2,3,5],[0,1,4,6,7])
theorem s7_tp:TabsP true s7_R s7_T s7_t:=mkTabsP (cutsGood s7_Z_ok (by decide+kernel)) (by decide+kernel)
def s7_PM:List Nat:=[4,8,32]
def s7_QM:List Nat:=[1,2,16,64,0x80]
def s7_C16:=toC16 s7_t.cuts
theorem s7_cfg:DagCfg true s7_R s7_T s7_E s7_t 1 31 32 0x421 0x7fff s7_PM s7_QM s7_C16:=mkDagCfg s7_B s7_tp (by decide+kernel)
def s7_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s7s:=Packed.states g_in3 g_bank 12
def s7h:=Packed.hints s7_code
def s7_d_3:=s7s 1 [63]
theorem s7_l_3:LevelN true s7_T 3 s7_d_3:=levelStep_fast (nx:=[]) (s7h 0 1 [0]) s7_cfg (LevelN_nil true s7_T 2) rfl (by decide+kernel)
theorem s7_L:LowN true s7_R s7_T 4:=lowSearch s7_B s7_l_3 (by decide+kernel)

def s8_T:Nat:=0x2ec02ec02ec02ec
def s8_R:List Nat:=[0,1,2,3]
def s8_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s8_B:baseOK s8_T s8_R s8_E=true:=by decide+kernel
theorem s8_s_0:SliceProp true s8_R s8_T (0x3333333333333333,4,[0,2,3],false):=mkSlice (w:=0) s8_B s1_B s1_L (by decide+kernel)
theorem s8_s_1:SliceProp true s8_R s8_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s8_B s5_B s5_L (by decide+kernel)
theorem s8_s_2:SliceProp true s8_R s8_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s8_B s7_B s7_L (by decide+kernel)
def s8_Z:List SliceD:=[(0x3333333333333333,4,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s8_Z_ok:∀ s ∈ s8_Z,SliceProp true s8_R s8_T s:=by
 intro s hs;simp only [s8_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s8_s_0
 · exact s8_s_1
 · exact s8_s_2
def s8_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s8_t:Tabs:=(s8_C.map (mkCut true s8_Z),[2,3,5,6,7,9],[0,1,4,8,10,11,12,13,14,15])
theorem s8_tp:TabsP true s8_R s8_T s8_t:=mkTabsP (cutsGood s8_Z_ok (by decide+kernel)) (by decide+kernel)
def s8_PM:List Nat:=[4,8,32,64,0x80,0x200]
def s8_QM:List Nat:=[1,2,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s8_C16:=toC16 s8_t.cuts
theorem s8_cfg:DagCfg true s8_R s8_T s8_E s8_t 3 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s8_PM s8_QM s8_C16:=mkDagCfg s8_B s8_tp (by decide+kernel)
def s8_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s8s:=Packed.states g_in4 g_bank 12
def s8h:=Packed.hints s8_code
def s8_d_5:=s8s 1 [0x7f]
theorem s8_l_5:LevelN true s8_T 5 s8_d_5:=levelStep_fast (nx:=[]) (s8h 0 3 [0]) s8_cfg (LevelN_nil true s8_T 4) rfl (by decide+kernel)
theorem s8_L:LowN true s8_R s8_T 6:=lowSearch s8_B s8_l_5 (by decide+kernel)

def s9_T:Nat:=0x2c802c802c802c8
def s9_R:List Nat:=[0,1,2,3]
def s9_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
theorem s9_B:baseOK s9_T s9_R s9_E=true:=by decide+kernel
theorem s9_s_0:SliceProp true s9_R s9_T (0xaaaaaaaaaaaaaaaa,4,[1,2,3],false):=mkSlice (w:=1) s9_B s4_B s4_L (by decide+kernel)
theorem s9_s_1:SliceProp true s9_R s9_T (0xf0f0f0f0f0f0f0f,4,[0,1,3],false):=mkSlice (w:=0) s9_B s1_B s1_L (by decide+kernel)
def s9_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,4,[0,1,3],false)]
theorem s9_Z_ok:∀ s ∈ s9_Z,SliceProp true s9_R s9_T s:=by
 intro s hs;simp only [s9_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s9_s_0
 · exact s9_s_1
def s9_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s9_t:Tabs:=(s9_C.map (mkCut true s9_Z),[3,6,7,9],[0,1,2,4,5,8,10,11,12,13,14,15])
theorem s9_tp:TabsP true s9_R s9_T s9_t:=mkTabsP (cutsGood s9_Z_ok (by decide+kernel)) (by decide+kernel)
def s9_PM:List Nat:=[8,64,0x80,0x200]
def s9_QM:List Nat:=[1,2,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s9_C16:=toC16 s9_t.cuts
theorem s9_cfg:DagCfg true s9_R s9_T s9_E s9_t 2 0xfff 0x1000 0x1001001001 0xffffffffffff s9_PM s9_QM s9_C16:=mkDagCfg s9_B s9_tp (by decide+kernel)
def s9_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (65541,2) else (65537,2)) else (65544,1))
def s9s:=Packed.states g_in4 g_bank 12
def s9h:=Packed.hints s9_code
def s9_d_3:=s9s 5 [0x784c961cf2e10d3ae8b8235d]
theorem s9_l_3:LevelN true s9_T 3 s9_d_3:=levelStep_fast (nx:=[]) (s9h 0 2 [0]) s9_cfg (LevelN_nil true s9_T 2) rfl (by decide+kernel)
def s9_x_3:=toC256 s9_d_3
def s9_d_4:=s9s 4 [0x7809842139f]
theorem s9_l_4:LevelN true s9_T 4 s9_d_4:=levelStep_fast (nx:=s9_x_3) (s9h 4 2 [52]) s9_cfg s9_l_3 rfl (by decide+kernel)
def s9_x_4:=toC256 s9_d_4
def s9_d_5:=s9s 1 [0x7f]
theorem s9_l_5:LevelN true s9_T 5 s9_d_5:=levelStep_fast (nx:=s9_x_4) (s9h 2 2 [0]) s9_cfg s9_l_4 rfl (by decide+kernel)
theorem s9_L:LowN true s9_R s9_T 6:=lowSearch s9_B s9_l_5 (by decide+kernel)

def s10_T:Nat:=0xefe0efe0efe0efe
def s10_R:List Nat:=[0,1,2,3]
def s10_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
theorem s10_B:baseOK s10_T s10_R s10_E=true:=by decide+kernel
theorem s10_s_0:SliceProp true s10_R s10_T (0x5555555555555555,3,[1,2,3],false):=mkSlice (w:=0) s10_B s2_B s2_L (by decide+kernel)
def s10_Z:List SliceD:=[(0x5555555555555555,3,[1,2,3],false)]
theorem s10_Z_ok:∀ s ∈ s10_Z,SliceProp true s10_R s10_T s:=by
 intro s hs;simp only [s10_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s10_s_0
def s10_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s10_t:Tabs:=(s10_C.map (mkCut true s10_Z),[1,2,3,4,5,6,7,9,10,11],[0,8,12,13,14,15])
theorem s10_tp:TabsP true s10_R s10_T s10_t:=mkTabsP (cutsGood s10_Z_ok (by decide+kernel)) (by decide+kernel)
def s10_PM:List Nat:=[2,4,8,16,32,64,0x80,0x200,0x400,0x800]
def s10_QM:List Nat:=[1,0x100,0x1000,0x2000,0x4000,0x8000]
def s10_C16:=toC16 s10_t.cuts
theorem s10_cfg:DagCfg true s10_R s10_T s10_E s10_t 1 63 64 0x41041041041041 0xfffffffffffffff s10_PM s10_QM s10_C16:=mkDagCfg s10_B s10_tp (by decide+kernel)
def s10_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s10s:=Packed.states g_in4 g_bank 12
def s10h:=Packed.hints s10_code
def s10_d_3:=s10s 1 [0x7f]
theorem s10_l_3:LevelN true s10_T 3 s10_d_3:=levelStep_fast (nx:=[]) (s10h 0 1 [0]) s10_cfg (LevelN_nil true s10_T 2) rfl (by decide+kernel)
theorem s10_L:LowN true s10_R s10_T 4:=lowSearch s10_B s10_l_3 (by decide+kernel)

def s11_T:Nat:=0x8a808a808a808a8
def s11_R:List Nat:=[0,1,2,3]
def s11_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,5,13)]
theorem s11_B:baseOK s11_T s11_R s11_E=true:=by decide+kernel
def s11_Z:List SliceD:=[]
theorem s11_Z_ok:∀ s ∈ s11_Z,SliceProp true s11_R s11_T s:=fun _ h=>by cases h
def s11_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s11_t:Tabs:=(s11_C.map (mkCut true s11_Z),[3,5,7,11],[0,1,2,4,6,8,9,10,12,13,14,15])
theorem s11_tp:TabsP true s11_R s11_T s11_t:=mkTabsP (cutsGood s11_Z_ok (by decide)) (by decide+kernel)
def s11_PM:List Nat:=[8,32,0x80,0x800]
def s11_QM:List Nat:=[1,2,4,16,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s11_C16:=toC16 s11_t.cuts
theorem s11_cfg:DagCfg true s11_R s11_T s11_E s11_t 0 0xfff 0x1000 0x1001001001 0xffffffffffff s11_PM s11_QM s11_C16:=mkDagCfg s11_B s11_tp (by decide+kernel)
def s11_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s11s:=Packed.states g_in4 g_bank 12
def s11h:=Packed.hints s11_code
def s11_d_3:=s11s 1 [0x7f]
theorem s11_l_3:LevelN true s11_T 3 s11_d_3:=levelStep_fast (nx:=[]) (s11h 0 0 [0]) s11_cfg (LevelN_nil true s11_T 2) rfl (by decide+kernel)
theorem s11_L:LowN true s11_R s11_T 4:=lowSearch s11_B s11_l_3 (by decide+kernel)

def s12_T:Nat:=0xaea0aea0aea0aea
def s12_R:List Nat:=[0,1,2,3]
def s12_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,5,13)]
theorem s12_B:baseOK s12_T s12_R s12_E=true:=by decide+kernel
def s12_Z:List SliceD:=[]
theorem s12_Z_ok:∀ s ∈ s12_Z,SliceProp true s12_R s12_T s:=fun _ h=>by cases h
def s12_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s12_t:Tabs:=(s12_C.map (mkCut true s12_Z),[1,3,5,6,7,9,11],[0,2,4,8,10,12,13,14,15])
theorem s12_tp:TabsP true s12_R s12_T s12_t:=mkTabsP (cutsGood s12_Z_ok (by decide)) (by decide+kernel)
def s12_PM:List Nat:=[2,8,32,64,0x80,0x200,0x800]
def s12_QM:List Nat:=[1,4,16,0x100,0x400,0x1000,0x2000,0x4000,0x8000]
def s12_C16:=toC16 s12_t.cuts
theorem s12_cfg:DagCfg true s12_R s12_T s12_E s12_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s12_PM s12_QM s12_C16:=mkDagCfg s12_B s12_tp (by decide+kernel)
def s12_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s12s:=Packed.states g_in4 g_bank 12
def s12h:=Packed.hints s12_code
def s12_d_3:=s12s 1 [0x7f]
theorem s12_l_3:LevelN true s12_T 3 s12_d_3:=levelStep_fast (nx:=[]) (s12h 0 0 [0]) s12_cfg (LevelN_nil true s12_T 2) rfl (by decide+kernel)
theorem s12_L:LowN true s12_R s12_T 4:=lowSearch s12_B s12_l_3 (by decide+kernel)

def s13_T:Nat:=0x2c8ecc802c8ecc8
def s13_R:List Nat:=[0,1,2,3,4]
def s13_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,2,6),(3,2,10),(4,9,25)]
theorem s13_B:baseOK s13_T s13_R s13_E=true:=by decide+kernel
theorem s13_s_0:SliceProp true s13_R s13_T (0x2200220022002200,3,[2,4],false):=mkSlice (w:=9) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_1:SliceProp true s13_R s13_T (0xa0a00000a0a0000,3,[1,3],false):=mkSlice (w:=17) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_2:SliceProp true s13_R s13_T (0xa000a000a000a00,3,[1,4],false):=mkSlice (w:=9) s13_B s0_B s0_L (by decide+kernel)
theorem s13_s_3:SliceProp true s13_R s13_T (0xf000f000f000f00,4,[0,1,4],false):=mkSlice (w:=8) s13_B s7_B s7_L (by decide+kernel)
theorem s13_s_4:SliceProp true s13_R s13_T (0x4444444444444444,3,[2,3,4],false):=mkSlice (w:=2) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_5:SliceProp true s13_R s13_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s13_B s9_B s9_L (by decide+kernel)
theorem s13_s_6:SliceProp true s13_R s13_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_7:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false):=mkSlice (w:=4) s13_B s12_B s12_L (by decide+kernel)
theorem s13_s_8:SliceProp true s13_R s13_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s13_B s10_B s10_L (by decide+kernel)
theorem s13_s_9:SliceProp true s13_R s13_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s13_B s8_B s8_L (by decide+kernel)
theorem s13_s_10:SliceProp true s13_R s13_T (0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false):=mkSlice (w:=1) s13_B s6_B s6_L (by decide+kernel)
theorem s13_s_11:SliceProp true s13_R s13_T (0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false):=mkSlice (w:=0) s13_B s3_B s3_L (by decide+kernel)
theorem s13_s_12:SliceProp true s13_R s13_T (0xa0a0a0a0a0a0a0a0,3,[1,3,4],false):=mkSlice (w:=5) s13_B s2_B s2_L (by decide+kernel)
theorem s13_s_13:SliceProp true s13_R s13_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s13_B s11_B s11_L (by decide+kernel)
def s13_Z:List SliceD:=[(0x2200220022002200,3,[2,4],false),(0xa0a00000a0a0000,3,[1,3],false),(0xa000a000a000a00,3,[1,4],false),(0xf000f000f000f00,4,[0,1,4],false),(0x4444444444444444,3,[2,3,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0xf0f0f0f0f0f0f0f0,4,[1,0,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xaaaaaaaaaaaaaaaa,6,[1,2,3,4],false),(0xf0f0f0f0f0f0f0f,7,[0,1,3,4],false),(0xa0a0a0a0a0a0a0a0,3,[1,3,4],false),(0x5555555555555555,4,[1,2,3,4],false)]
theorem s13_Z_ok:∀ s ∈ s13_Z,SliceProp true s13_R s13_T s:=by
 intro s hs;simp only [s13_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s13_C:=uC [0x40615029411020c430b19310741631030882c62044c61d858098c220501310441630e31082c64c411058498c420b11318741631020882c6288584110b11118440a20e42c244621058c210b18620a10042c614828c390509018841612431082c410858c390b0163084140680c1882160280480800e01802804006008008002a,0x50c310208c2c448615028c30c3a0501711318761650c31030ec2c62044c611858c808220b28020518861640e40c310c2ca14620411858898c220b0b]
def s13_t:Tabs:=(s13_C.map (mkCut true s13_Z),[3,6,7,10,11,13,14,15,19,22,23,25],[0,1,2,4,5,8,9,12,16,17,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s13_tp:TabsP true s13_R s13_T s13_t:=mkTabsP (cutsGood s13_Z_ok (by decide+kernel)) (by decide+kernel)
def s13_PM:List Nat:=[8,64,0x80,0x400,0x800,0x2000,0x4000,0x8000,0x80000,0x400000,0x800000,0x2000000]
def s13_QM:List Nat:=[1,2,4,16,32,0x100,0x200,0x1000,0x10000,0x20000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s13_C16:=toC16 s13_t.cuts
set_option maxHeartbeats 0 in
theorem s13_cfg:DagCfg true s13_R s13_T s13_E s13_t 53 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s13_PM s13_QM s13_C16:=mkDagCfg s13_B s13_tp (by decide+kernel)
def s13_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (65540,11) else (65538,11)) else (bif bt v 10 then (1091,11) else (827,11))) else (bif bt v 9 then (bif bt v 10 then (368,11) else (315,11)) else (957,10))) else (bif bt v 8 then (bif bt v 9 then (902,10) else (881,10)) else (bif bt v 9 then (873,10) else (716,10)))) else (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (367,10) else (366,10)) else (bif bt v 9 then (295,10) else (252,10))) else (bif bt v 8 then (bif bt v 9 then (244,10) else (243,10)) else (bif bt v 9 then (135,10) else (122,10))))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (121,10) else (59,10)) else (bif bt v 9 then (55,10) else (54,10))) else (bif bt v 8 then (bif bt v 9 then (53,10) else (40,10)) else (bif bt v 9 then (39,10) else (38,10)))) else (bif bt v 7 then (bif bt v 8 then (65539,9) else (896,9)) else (bif bt v 8 then (598,9) else (369,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (312,9) else (296,9)) else (bif bt v 8 then (37,9) else (36,9))) else (bif bt v 7 then (bif bt v 8 then (35,9) else (34,9)) else (bif bt v 8 then (33,9) else (32,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (29,9) else (28,9)) else (bif bt v 8 then (26,9) else (24,9))) else (bif bt v 7 then (bif bt v 8 then (22,9) else (2,9)) else (903,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (57,8) else (31,8)) else (bif bt v 7 then (30,8) else (27,8))) else (bif bt v 6 then (bif bt v 7 then (25,8) else (23,8)) else (bif bt v 7 then (21,8) else (20,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (17,8) else (16,8)) else (bif bt v 7 then (15,8) else (11,8))) else (bif bt v 6 then (bif bt v 7 then (3,8) else (0,8)) else (19,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (18,7) else (14,7)) else (bif bt v 6 then (12,7) else (10,7))) else (bif bt v 5 then (bif bt v 6 then (9,7) else (1,7)) else (13,6))) else (bif bt v 4 then (bif bt v 5 then (6,6) else (5,6)) else (8,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (7,5) else (4,5)) else (65544,4)) else (bif bt v 3 then (65541,4) else (65537,4)))) else (bif bt v 1 then (bif bt v 2 then (65543,3) else (65542,3)) else (65536,2)))
def s13s:=Packed.states g_in5 g_bank 12
def s13h:=Packed.hints s13_code
def s13_d_3:=s13s 8 [0x142e0b84744933e0a6c744c272a8b80d48214f81970cb20b700cd0429f051306ba7c3]
theorem s13_l_3:LevelN true s13_T 3 s13_d_3:=levelStep_fast (nx:=[]) (s13h 0 53 [0]) s13_cfg (LevelN_nil true s13_T 2) rfl (by decide+kernel)
def s13_x_3:=toC256 s13_d_3
abbrev s13L4:=LevelN true s13_T 4
theorem s13g4 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 3 53 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s13_PM s13_QM s13_C16 s13_x_3 Wp hs=true):s13L4 Wp:=levelStep_fast (nx:=s13_x_3) hs s13_cfg s13_l_3 rfl h
def s13d4_0:=s13s 48 [0x8684fe1ad907d0a1f162c412c6a862e418206ac1b67c3481a1ef4d5c25d4125d1b367a1b350f70c3a862e42849e0fb61a35f52818fa4101f22073e0b50e9660386c09cb155059c1902d87115aaa1092ac1cb3020ac595365a286d35205b0d93b1a550c8eb503061593e4a1c3409ca3a0f954ea0abd95205a12544f095040a7d5,0x932a386b455ec544a3418d368a1e16d61c412c6867d43b]
set_option maxHeartbeats 0 in
theorem s13l4_0:s13L4 s13d4_0:=s13g4 (s13h 0 53 [0]) (by decide+kernel)
def s13d4_1:=s13s 48 [0x16f23dc28e0fd328980a93e166dd436d89e12608acf8685bc1528f51087c15222b476c03350f0d4a03351709318705482fd170d083350f07ea2e126082cf8383bd43e8e8b7cdb28b83bc19a8086d74056c19a8783f497981dd60ea14b128903d4d086d543dd07bd3536989e1041222d3e1a0cd45c24c61c1521f345c9362b175,0x28941f1aeb06c33140b7a4708e1a898b1ba09ca350b6a8f301f2c5a88c8f0cfb0e1c3304981393e1a]
set_option maxHeartbeats 0 in
theorem s13l4_1:s13L4 s13d4_1:=s13g4 (s13h 2 53 [0x35f1]) (by decide+kernel)
def s13d4_2:=s13s 48 [0x808c5b840b683352ea2b1785bcdbe8f51487c22a816f4788ac19a9d36f87c19a47870d410272c35c02a42567c1c1fa45c5054a0f0822b0959f0d10684e51d16f82a5170b7a3c4565d106833507a89d83b8042b80cfb8e143830d6b045ec387c54b0813550ea26163e161022a83d44c2089f0b06682152b2c9d0879d427208579,0x1c30e085628081153e165c725c202fd871cd84550f0d7a6c4560fd43bf010a94dc30e08562]
set_option maxHeartbeats 0 in
theorem s13l4_2:s13L4 s13d4_2:=s13g4 (s13h 2 54 [0x19f1]) (by decide+kernel)
def s13d4_3:=s13s 48 [0x67d550e183f50e843d47066b1a10f09ca550849d0669f1aa2d0f870d3a6c725c19ac384e5849d054a4e0204e4f8a82a42da85c204e58cb80548214f89970c9b50102727c6433e81ad07ea045e5705487c51b09a83f51775d0e1a8204e4b1f0d797081a951dc04e51a840d4a8143616e110214b2701840d4a4a015258f8b2e1bb,0xa0b3490811f51a16f604a411ab2ba7537087aa2f328083633e161a9190a170b6a8e11507cb0b0cf98e16f53420]
set_option maxHeartbeats 0 in
theorem s13l4_3:s13L4 s13d4_3:=s13g4 (s13h 14 55 [0x749bf9ff7137c6df0909b7c6df1]) (by decide+kernel)
def s13d4_4:=s13s 48 [0x343c35a20552a0f9607c54b0841361aa01df60f85904c5d080f915a9f0b209a3a0f99c58f8280960f82cb355d124d350a18d750361054a1709ca55084a170635d528054b1324f9875011d164e0620f1aea170811560e2b352808cb13080cd50e59811d07bcf8a924cb21d08e81f27c4cb27421e1ef46ae823e91c203e411a7d9,0x56e097601f215d5056e59858455870f7a55087b43501d12c7e1216d6043d4708f87454d086e547a8c476113a281251a6a6e]
set_option maxHeartbeats 0 in
theorem s13l4_4:s13L4 s13d4_4:=s13g4 (s13h 7 59 [0xb7ddf77c2475f1]) (by decide+kernel)
def s13d4_5:=s13s 11 [0x1151ceb16a3546c94a0f961611f6341f25c96654668dd815ba8b0879a6101f21d13e19108b02da0852c7cb]
set_option maxHeartbeats 0 in
theorem s13l4_5:s13L4 s13d4_5:=s13g4 (s13h 0 53 [0]) (by decide+kernel)
def s13_d_4:=((s13d4_0++(s13d4_1++s13d4_2))++(s13d4_3++(s13d4_4++s13d4_5)))
theorem s13_l_4:s13L4 s13_d_4:=(LA (LA s13l4_0 (LA s13l4_1 s13l4_2)) (LA s13l4_3 (LA s13l4_4 s13l4_5)))
def s13_x_4:=toC256 s13_d_4
abbrev s13L5:=LevelN true s13_T 5
theorem s13g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 4 53 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s13_PM s13_QM s13_C16 s13_x_4 Wp hs=true):s13L5 Wp:=levelStep_fast (nx:=s13_x_4) hs s13_cfg s13_l_4 rfl h
def s13d5_0:=s13s 48 [0x82c0a0d839f610558183d8da8d9d370c1ca5d6a056525376a12a50dd684a727c12ac70cba80950f9b2548fd4544ec20a0d3e40b1f840c1a7c92a3f20b9dc306950562bd3748373825387e12b32e1294dee0465c40ab5f89bd665cd8da85652d1cfa828ac090b5c3065506ca9b860c28a87c506c1cfb082ac0c1b2b32e54547f5,0x146e9b860c1]
set_option maxHeartbeats 0 in
theorem s13l5_0:s13L5 s13d5_0:=s13g5 (s13h 27 53 [0x2c573e58c8db1b7c4df15b7c4df12cb57cbd7c5a6ffcb]) (by decide+kernel)
def s13d5_1:=s13s 48 [0x7d8f501454ec212b53ea450fc12ac70c7be5a85ac25663c25297dc082073e3d4863f18fabd40b8576a411fa8fc8956ee6f10fcddec51e9665cdde9b9bb584a961bad84a765d42a610b30e4a95bba50119996604141b2e40b4dc20e7d97364a28ed3720a8465c4569a966040c1b2e4955bba158b14721836d4dd286e72a84a777,0x1bbc20c]
set_option maxHeartbeats 0 in
theorem s13l5_1:s13L5 s13d5_1:=s13g5 (s13h 31 65 [0x4b57c4b39f71491cf8848b4bc96122d19092912c55a596d]) (by decide+kernel)
def s13d5_2:=s13s 48 [0xd68466bc081596b5ee88c53d08d5781042720f9a894d3a15936836c4269a894d3a1593683ec4269a83fc2b28941f2b99b379a3e2af5cce9bd51f50a5163631f170b1ea4f47d40b858d906549ac7a92cbe106be8f37a83f50b9c58b8584190858f8f52487e2055cae841b2a7d48e3f1b28a0d6e6f30fd40466fe05151f0831f4f,0xd9d049e0fb47a231504529b0231678104a6c75f34462]
set_option maxHeartbeats 0 in
theorem s13l5_2:s13L5 s13d5_2:=s13g5 (s13h 15 76 [0x129f72a9df1919096911ebe6f091]) (by decide+kernel)
def s13d5_3:=s13s 48 [0x1bfd9599701fe96ae1caa854d6680b952082e353ae15503e3550ad858642baf3c225e1bc35616153c21bf50f966040b0b3a1ab06da7a12920dabd4be3f52e91035dcdf61fb865d42b615f90ce925d14b686f9208a594f9be47e106ce9f3678fc21bdd3e6cd1fbcf0824f57a95c125c3f0824f0af9f1ea550fcb30203ec2be7dd,0x2e5608ccb29e10e029f53087e3236]
set_option maxHeartbeats 0 in
theorem s13l5_3:s13L5 s13d5_3:=s13g5 (s13h 34 78 [0xa134b2c246573e3d12d24256465a4da295329df1909e8c425546d091]) (by decide+kernel)
def s13d5_4:=s13s 48 [0xd1e6d49669e97342b6cd4208d59d128d047ae15720fc863ae18704bb1419e27f63483aa08dd381a7a10b96ce9076423df80b307d9f1a92c495e58f8741f2cd8b9d533aa694533a1f142b4a243990d6a9d15caa907e654ca8f8ae59b1428b958ea866e433a1ab119b1ea6347c3e2cd882446693aa02163f161ad17a115482c9cd,0x20b9c5d27c3ae24335b0c782fd57080db674843413d087054f9b44173c1fb808e55]
set_option maxHeartbeats 0 in
theorem s13l5_4:s13L5 s13d5_4:=s13g5 (s13h 14 90 [0x6464b09149555293909195]) (by decide+kernel)
def s13d5_5:=s13s 48 [0x782fd3f60de101f89f38683858fc203312f2e8ad6c29ce12b7102ad6c2bfe2de603fd4ea7707091f926d4ea86e15b582482c7e34847b17aa730fcb30202ed9d117c841c1c74287ae055ee542dacb8826833aa7147c33f4197537a1f70e06b6439515cd063a49963c35a2e365d4da8f8abc5c6c75c32f219d1178ba55708a6b5f,0x53ca1c350e169f9887dc191b0425accbd84]
set_option maxHeartbeats 0 in
theorem s13l5_5:s13L5 s13d5_5:=s13g5 (s13h 19 99 [0x2cb696d2cb149593969798929091091]) (by decide+kernel)
def s13d5_6:=s13s 48 [0x2631e0a917c1120fb574217653e6d30fc12ec50a7be688b5808990a7412a6b840f9c83e3a7159caf5428fc3e608d4f421c4d3ea830fc22267c4bcc0f9a370d5a9e08906da410baf20f8e9c44baa8f42374e1f210a8106da3d2e99ba11aaf024863a06db65077c1f69a92d46469ba9fec2096b395ea7d0fc84a32355c202a7b5f,0x77909d4e8acd8119044b2ea89274a874dc23280fd4066a3e1]
set_option maxHeartbeats 0 in
theorem s13l5_6:s13L5 s13d5_6:=s13g5 (s13h 15 102 [0x1d1e949ca484ab743252232d5]) (by decide+kernel)
def s13d5_7:=s13s 48 [0x4c3d08dd38ec842a441b68f5f34747213684142a9d08cb2e4b93cbaba38da6e1193c9f38d8fc9664b74f41fa80cd47c24c63c152793ea8f1f842eda3e10d568a157bf0be15b98af546854587ee0232e08d4f422265e607751ba811aab6111f795e40f2f446a25163ce32410e2e9f36a87e2e7504104b01711d0b1d09601127cf,0xa972087234f9b5c2a543f09318f390a74e3e0fb56aa]
set_option maxHeartbeats 0 in
theorem s13l5_7:s13L5 s13d5_7:=s13g5 (s13h 25 105 [0x2bd00e400e400d600d6160380038803790100e274b01bc01c001bc01b801b87901b401b401b001b01]) (by decide+kernel)
def s13d5_8:=s13s 48 [0x17e9ba007ea03425f155e8400cd47c34297a00930f8f5568fd002a50f8444cbcc105add5563f066a64bd55286d947c5be899706ea7c27d003bd11f1b553a2a94820ff13eaa31fbcf08394c550a5ff16f3039e93fc5ecc086ab553e3f9c0cd4bc25a9f7477f808d47b302bec093d130f70cba866c1760fb67553a8a9b454c845f,0x7cb087cb3022263d7f8930]
set_option maxHeartbeats 0 in
theorem s13l5_8:s13L5 s13d5_8:=s13g5 (s13h 30 59 [0x3e803e01ffbe03d9ef87fef80ee00f0740780603b003b003b803b00398039803a003a803a00399d68c04e1df01c81]) (by decide+kernel)
def s13d5_9:=s13s 48 [0x249d02a56eab10fcbbec2eeb0286c07eb038aa980a9602de63dc387042b8a112cb09301ba7c79b743f0818563c736816f4bc50e1261f1e6db1f88ad3d09f18f066a0a2d2f2cc0814f63cf1d2cc468e4a6f984bb4b430a9f0512806ea0a1c15283e1114c3e8ee82328df97c987c9c35280fd4066a3e12631e0a96c87c222b07cf,0xbc20a947c2725ebe38498d38a]
set_option maxHeartbeats 0 in
theorem s13l5_9:s13L5 s13d5_9:=s13g5 (s13h 53 121 [0x200025002200238024c0248370244024037023c02382c08d008c23f02180214022c022802240200021002208fc080008600850084008303f020c18100740821a408100820081007e3a301fcf7c080007f007e08a101f415]) (by decide+kernel)
def s13d5_10:=s13s 48 [0xa947c5becbaae513360dd40c2a0a1c841bf103a50c2a7d56e3f1d2fc4faad47e1854f84bb4f5567312f08a8be59ae1354dc2dec7b861c12ec782158f96a192180bb63dc2ce1010ac74a1ab70cba856c21663dc2dd44c4ecb136f8a24c12631e289208a1f2f084987c3cb27c19aaf0879dc1520855db4139424e9f41522895f]
set_option maxHeartbeats 0 in
theorem s13l5_10:s13L5 s13d5_10:=s13g5 (s13h 61 149 [0x4919155eccbcbca34451242410494955dd6e43d9449d43d50fc9542a33930b3d9cc38c8c948db871de84dc52464243948948dc4afab4b]) (by decide+kernel)
def s13d5_11:=s13s 48 [0x334e528bc27c53cbc60a94bc21eb70429efe04e53d082b14f9b2c7e4175b84553ef3c2dff11a39397fe08ad0e8444c78375050e0cd43e1350a7b2e0cd2c87dc32ea0db0814f53cb204145a0b0be143603f581c5602a547b870ea0256e2cb8a89406ea8206158f1cda05bd2f1438463c4569e84f8c78335051612b4bc41a0fd5f,0x3cf7de1102868f84f8a78]
set_option maxHeartbeats 0 in
theorem s13l5_11:s13L5 s13d5_11:=s13g5 (s13h 63 164 [0xee80bb00ba00b93a40b800b300b70a40b600af00b63a4b2c0b300b5132eb40b213202c0ef5a05a005800588a175a0598ad016401620160015e5b87f680af00af3a6d0156015c0158015a015401585bfb405580550910815222405483d1]) (by decide+kernel)
def s13d5_12:=s13s 48 [0xca3d7cb844458fa3b8054a1b844458fc5850cbb700854e6f9b0888b1f8b054976e14223e665c747dc32e08562808ad837410a9d87d55ef3df78440548be11561cb4228f2cc080dd65c22a0bf4dc21cad01a9206e83f50f8444a7845430a81cd8375028707ea1f08884567c755769f74e197042b140466dc2dd47c4ec19a1f56f,0x80fd63c38a593e1c30f438a598f0e1a7a0a92ca78409]
set_option maxHeartbeats 0 in
theorem s13l5_12:s13L5 s13d5_12:=s13g5 (s13h 76 185 [0x680068047e033c033c03180338b7819c2be06589d340cd00c800cc3d81960192019001940192018a01900a040630063806300628d030403100e45e030c0308b7dbc0c400c300c20712060085018201807be0601efbf4f1740bf1e40bf1e63f8880be00bd0927480bd1eae9c8710e05e0205e0244e]) (by decide+kernel)
def s13d5_13:=s13s 48 [0x9ca9d087a82050d8440fd63c086054a971089ce022225ea71307ea02a412e87d105b58b850d80a9636e110214f94c2050d8440fd60228152c6c33ee380888fc983f49402a50f844419f3e2e0fd4054c842b0d15822f84441ad3e2e0fd405482ed0abf455ea3e22f55d107c59b78899e1a941b4a3e8826a95c2050d8f07e965f,0x3c054b742722f8424eb3a14340e282a50fa2]
set_option maxHeartbeats 0 in
theorem s13l5_13:s13L5 s13d5_13:=s13g5 (s13h 84 209 [0x4d4592bf3373d22d2332af894f965e70a564aba0e6d07b283fb14c85643afb408e4572099a84822b7164527d0c8904d90955491142750d14d1354132d084935b426a842464a6cd50b542b2f35251649b7b5413125161]) (by decide+kernel)
def s13d5_14:=s13s 48 [0xce6b46d69e8acd4e9ea11909da3d50acb63636353c74e96d47a7163a760aecb30f5023756de7bb78411b8d8cf83c64259571b48be1a909aa48864258f8b86a429287c22ac785b59707c850d9b564a3e0fd208a9e1158e80a183f50f85bd8f0cfb2e21156c38aac553c0e2b742070d01c507ea1f441c353a0cd53c2043c1527d7,0xea50e5e9e883d82b3612fd4e8232da883d02329ed665c7408d3e35094]
set_option maxHeartbeats 0 in
theorem s13l5_14:s13L5 s13d5_14:=s13g5 (s13h 48 227 [0x3af1b62bffc7ff8848c890431fc4c7e123224d0c9798bbc61194e908c8c7e45175825c2ba8565e45522d708c81ca071]) (by decide+kernel)
def s13d5_15:=s13s 48 [0x2119407bd3d2cc09599708fa0db56ef9c2529bdc08abba0d7a6ed91004650f85bd80cd59e707bd9a8accc12d6061dd0464f8bce0f7a7a5e54dc25339677436b4dc25a818708ca1f2cdd09aa7a09563867542b210b31ae17ae940467259812b33a11f4094a7b70233a095405fa082d159e8acd42e7a17953d094ce6b46d608d7d,0x7bd0e6]
set_option maxHeartbeats 0 in
theorem s13l5_15:s13L5 s13d5_15:=s13g5 (s13h 28 241 [0x3dc2c0f600f62dfa6f6f6fd1b6afebd5f21b04db4fc0f533f9fa7e9f9bdad1]) (by decide+kernel)
def s13d5_16:=s13s 48 [0x8f493ec1409665c93e9b850d835d60d8580a965d42a610b30e35d5bba50119996604107b2e1154dc20acd971cda2b456ef9c2de9b92fc23059810232cb83356ef0232f50f7a6e73108cb6a28b4dc566a6cc4011965cb9ee93724fa0a051f741352c7c5c6c24f82558e19750ad842cc7a8749d9640820f4164f843c232b70f7bd,0x1d1ac]
set_option maxHeartbeats 0 in
theorem s13l5_16:s13L5 s13d5_16:=s13g5 (s13h 64 248 [0xbc9b9bbc9b884cc905d909c9bf75d9048d49ca9cf54a3226e327293cd284ae7cdf6ae9bed5b517fd191291523f748fc26e7236e1ccdd9dbc246455f]) (by decide+kernel)
def s13d5_17:=s13s 48 [0xf0e7a9cbda6fb081a1086a168526738bb009763c75a590f83e673365f143f38942d2d417b58dd863d4025d5b085ef43ee27163e1e5ed0f6a0b34b0811f63cbd69d97a541297590a6727610be36b107a1b84d5c38526738bb179404a9663c1f2bb1d5ce4564b85e745f5997270434f8b5404b55b6c12c31ea025a9d964083a95f,0x3bc41687c6de6215841eb1f171d5a6f7020e36f3e2e28b0e7a6ef3c20ea]
set_option maxHeartbeats 0 in
theorem s13l5_17:s13L5 s13d5_17:=s13g5 (s13h 22 268 [0x1b98424a2309e7ff8cdce7e325d5bd3f091eb463091]) (by decide+kernel)
def s13d5_18:=s13s 48 [0xde62e1b190c741f20f548236d41cdd0735407c83d53b56ca2b5c98e87d433761b3009563863df2d42d62b5aca3dc2ae11b6a0bb08215ac7c170a4d82c7e160f9636a0342e2c26ac3d41671611f31ee1c3a809e2f270b0b693e0972cada8b0bb56a8fd5a644c57739987e2df261b17260909d9d1b6a06bd1f16fd655c1de0bf5f,0xd5b663d5c28adf456ea3ee085acbab6d1f70a105]
set_option maxHeartbeats 0 in
theorem s13l5_18:s13L5 s13d5_18:=s13g5 (s13h 7 268 [0xb5c08781208781c4b]) (by decide+kernel)
def s13d5_19:=s13s 48 [0x3c10ae286ce2c1de1180b8b663ce82af3a299ec1d0d16ab9d87a8175846c9c59d045ed8b8e87ec0375808ab651e09565c10ac50115b05f82153b083ad4f904c7a73f2c87c25660b3025e55c17e3714dce7a2f8433ec305d60bfbc7c4ea19b05d836d5d084234fab943f080db53ec10852f39dab4e720db46a12c0584f8f571bd,0x1714bc20eb54fb04134f5b7c20a058f08ca3e281bcc9c292c207b0be6c]
set_option maxHeartbeats 0 in
theorem s13l5_19:s13L5 s13d5_19:=s13g5 (s13h 19 272 [0x913938376df6f253048a4cf56fa08e0c70609291]) (by decide+kernel)
def s13d5_20:=s13s 48 [0x7c5023af5bb44a345778ebd3d14086bd37087474f9b8c3f08205907c3a3212cc05b5819f65c29233c25e68ee012aab964fb807cadd5da1fd863c85e4314b61712658e84f8741f2c575a8207c58500ef6085e1716c7c6c9928ae94bc12ac70c782158f96a1921410176c7b84bc10ac7eb50ad84acc78dc5012a9784bcc0b8d84f,0xe8abb7035ac5c10ac501af56c22]
set_option maxHeartbeats 0 in
theorem s13l5_20:s13L5 s13d5_20:=s13g5 (s13h 18 275 [0x7212326f139b09612af21232722f223]) (by decide+kernel)
def s13d5_21:=s13s 48 [0x97a4356d4867213c8415c963e3dc05d90dcd3d0f8b0f05dc82c7e1a16d6043d970e8b3a22facc5dc30e097602158a1815d63dc047d972f5a3e115aca3dc041b69f171b097c51b9296b30f704cd55c21d353e6e51f97d4bd2bb3a58f433e770949d2d3d2149d253b087add5ea7d09486b537579a3f7033ecbabc49fb81021e7d7,0x5010f47610b31a095470bd6ca03a29e4206259d21aad4866b91b9]
set_option maxHeartbeats 0 in
theorem s13l5_21:s13L5 s13d5_21:=s13g5 (s13h 24 281 [0x12d10919295b78dbc244e7c127863b30ce6c7863b309b9bcb]) (by decide+kernel)
def s13d5_22:=s13s 48 [0x7c54782ec45ae3445ec0f8c86746422f8407cb1e2112c8f9d3cbd09a9577009570e211605b5410412a02558e0b31e2114ecb3176012ed585b410a815b87b04b8215a58415eb1e19f2c87d405254d867d87a804bb4b082855012a598f07c976e02ba58f8f6856e1ed40574b1f8b15b9765987107a8204659774a0f30810f2c7cf,0x5d8b9d8e88bc12acbabe51f11688cd80d5a9e0bb104b3aaf747c12ead8]
set_option maxHeartbeats 0 in
theorem s13l5_22:s13L5 s13d5_22:=s13g5 (s13h 35 287 [0x2f71978cec5ee268e42466ea09bc86e2091913e308c974123dba9a127292590948f5da5]) (by decide+kernel)
def s13d5_23:=s13s 48 [0xd042b02b704bb1b581b1ee057acbac051f0b7a9ea0386c75c067d8b88458dd804bb8b0b6a9408258d8a14ea2c7abfd1f5075161e0f90aeb1e2815bb1b0a1b2ea19304ab2ea021ec6c12ac70cea80e8b1921ab2a4336646e6ce92658f157c863ae035acbabf51f142c863a2b9128b1eafb47d40ae58d8946429ee8202ec6e67dd,0x16d04ab2eb0747c2db618f582a3e209558119b01ab04bb0f108b1bb009771616]
set_option maxHeartbeats 0 in
theorem s13l5_23:s13L5 s13d5_23:=s13g5 (s13h 32 110 [0x8e8089855144093009480929090248025201d201ce415050246021e3bc0d72bf0488048477823e02383bc11b2bf0478a9b9b91]) (by decide+kernel)
def s13d5_24:=s13s 27 [0xe75411f63c73a14363611504ab1eb1147c1f2a08fb1e0f92fbb1b252b1e5c904ab3ab0f47cba2c7423e09570e0f9538173b2eb0d47c42275363616f53dc070d8e871497ac6d616c79d3d5d7049963d6128fd80a1a811553c203e412e7db]
set_option maxHeartbeats 0 in
theorem s13l5_24:s13L5 s13d5_24:=s13g5 (s13h 26 276 [0x47404bc04b8a0812f1520470b78258025a3bc12e012b012d012c012b011a0116012a012a0e7c136f52a921]) (by decide+kernel)
def s13_d_5:=((((s13d5_0++(s13d5_1++s13d5_2))++(s13d5_3++(s13d5_4++s13d5_5)))++((s13d5_6++(s13d5_7++s13d5_8))++(s13d5_9++(s13d5_10++s13d5_11))))++(((s13d5_12++(s13d5_13++s13d5_14))++(s13d5_15++(s13d5_16++s13d5_17)))++((s13d5_18++(s13d5_19++s13d5_20))++((s13d5_21++s13d5_22)++(s13d5_23++s13d5_24)))))
theorem s13_l_5:s13L5 s13_d_5:=(LA (LA (LA (LA s13l5_0 (LA s13l5_1 s13l5_2)) (LA s13l5_3 (LA s13l5_4 s13l5_5))) (LA (LA s13l5_6 (LA s13l5_7 s13l5_8)) (LA s13l5_9 (LA s13l5_10 s13l5_11)))) (LA (LA (LA s13l5_12 (LA s13l5_13 s13l5_14)) (LA s13l5_15 (LA s13l5_16 s13l5_17))) (LA (LA s13l5_18 (LA s13l5_19 s13l5_20)) (LA (LA s13l5_21 s13l5_22) (LA s13l5_23 s13l5_24)))))
def s13_x_5:=toC256 s13_d_5
abbrev s13L6:=LevelN true s13_T 6
theorem s13g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 5 53 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s13_PM s13_QM s13_C16 s13_x_5 Wp hs=true):s13L6 Wp:=levelStep_fast (nx:=s13_x_5) hs s13_cfg s13_l_5 rfl h
def s13d6_0:=s13s 48 [0x1cfa10550306875542fca364408790112b7060a6c5a857d01f6b794b52c8f7c2544141872a060d0eaa1a2fcafeb25c4bcb76cbf44b7060a6c5ed05bca4f4506c1cfb082ac0c1ae6051502435137141a060cbfaccb8b977a814540b087f59971737afd6a2a7d]
set_option maxHeartbeats 0 in
theorem s13l6_0:s13L6 s13d6_0:=s13g6 (s13h 124 53 [0x1e905ee2cd357ad1d96a97a2b2d79b9152edfa91eaf71fdee3cb1eb6daaab6db6d8aaaa94a48d4dcecf457a3d1595eaf57bd14937fabd6894ebf9fe8a962d213ef8f2d2624b1929c7dbeb8fef71e3d2ddf137fa58ebe3d69bfaf8d5573]) (by decide+kernel)
def s13d6_1:=s13s 48 [0xb170f8bf11aae5d97f4159973637a1595cad21b8f4b23df08979112fcf2022428a9f6863e82e120a28a0d1a25690515b2340db20a2858504ad5c81453f7dc82e3f79e115f592e081d05c21592e17ed162a7efb92acfc11a3d0a284456eb133f76ef5cb2ddeb842a828377]
set_option maxHeartbeats 0 in
theorem s13l6_1:s13L6 s13d6_1:=s13g6 (s13h 86 115 [0x16334d5445d54ed56423273112ca494f45ab1ff463f8fc7aefaf7ad2c632fbd8285464e57aabd1d7f47bafe8f57bafec45efafbf52490f7df555496999c91e924aa45394d90db]) (by decide+kernel)
def s13d6_2:=s13s 48 [0x8c55e591e7840acabddf1188fcb23d70842130afa6e2534f895d02b26f6c2134de5036d3d12aa094d3e25740ac9bd1084d37940fb4f42b2392d07fca5a9d5c7a2554e8566825a597c6be1f82558e19f50b99b170a10645f08598f70bf6ca172f6105c28d10647f09599f094a7f70233e2055cbd686ca8095405fae7f]
set_option maxHeartbeats 0 in
theorem s13l6_2:s13L6 s13d6_2:=s13g6 (s13h 102 152 [0x522aaaab36c25a32d2968ab425a32d2918ab4246a6a4eaaa8682159e8d2a4a244d2290fe92892924865a15591928a4e527df12c7bd2d52a6a189268ca5284c2a9e8925554b45934550d5412324d5643593548a1b886de8e7d]) (by decide+kernel)
def s13d6_3:=s13s 48 [0x3df084161bc8d06ac2c286fd1f858481b6a93dac9708368b233f7dc81a3f20dd04f6b25c3f934682f44663f2c8f7c2057d1a1b3857d0dee1a127857d16423f07d857d3d1b3afc1f6a97ab1f3f3ac86899e823117c24a907ceb44cf2082314fde049520fbd58e858d808c502c28104a68fac6482b22314f]
set_option maxHeartbeats 0 in
theorem s13l6_3:s13L6 s13d6_3:=s13g6 (s13h 100 189 [0x509392e925a5a32525f462b9f4467239db15cf3d7f57bafe8f57a31e6d2485667655727ad1939698911aace63a956aaf47a922d55e8f3cea42425e6a46e466465a6e5a52f3339232392d15]) (by decide+kernel)
def s13d6_4:=s13s 48 [0xad902cc46a9e98050c065f08601468c067f0875b4f98043f0c4aa67495e591f0c4aa5e92bc3f04ab1c33ea15b55219d172a08cc5f08598f70bf74a022f6f022a907deb42e541198fe12b33e1294fee04547cf9c04012abf15faf7e27f59970737afd41fe81034f4b31f74250617fd52f564a3f11aaec362a93d0b0965f]
set_option maxHeartbeats 0 in
theorem s13l6_4:s13L6 s13d6_4:=s13g6 (s13h 98 224 [0x4148903dc0410040c03ac03f403f49903d4040c2fea40e9010201010bfcfc0ea32410000ff00fe13f03f42fc0e500fb3a40fa00f900f800f700f533f4fcb03a01f5a303dc681ce0c0f61a07a8d03982f36e7e9fb40e40925659c8c0f200f200f11ad196303b8d7960769af03c003bc03b803b403b003ac03a803a403a0696d1,0x848d0420041c0418e903a403b0c9]) (by decide+kernel)
def s13d6_5:=s13s 48 [0xe0dba0bd3828fcc0f417ab2f0096afdd2dc11b417a4b90fc233bc9b507ab3b39bdf479b50ada08d5051a87614f676ca07d6acb47e113f3883e9f8413fa3d65605d23f302a10745f080b3907ceb460520841d4fdb02ce42fa10b968f9d7cb23c83a1a3aeb64fdb02cc1b6d8fbd594859387ff177440fb56a119dbcc440b33c7f5,0x585f82fd6]
set_option maxHeartbeats 0 in
theorem s13l6_5:s13L6 s13d6_5:=s13g6 (s13h 51 266 [0x2de8b55aad697d29e962d13912d5aad58a8bea6aad6e7d4a442465731b4c6c12de8e6d]) (by decide+kernel)
def s13d6_6:=s13s 48 [0x48674b19e136483ef4ece3fb0af05f9ff6036d7a5f31f86855e1b1d8bd3b287f59972735ff17f30dfb01f6bd2ee8fc2b6af0c4ec5ebbf2c8f7c202ed1a11782ed03e21df82ed36485e9c1c2cccfddf3b19facc43770cb825d8a15fa1219d171904174a3ee9c045dde04a120fbd685c682e91fc236a07df]
set_option maxHeartbeats 0 in
theorem s13l6_6:s13L6 s13d6_6:=s13g6 (s13h 98 206 [0xd2dad04e8cfb41393dfef2d1edb65826e66d682727bc1371ad04d804d404bc03b07782263bc0d80122013401330112013200d2013100ea00eb00d40130011100d7012f01102bf035804b803a804b4afc0e91304b004ac035004a804a477d7e09300690092809200741d046c048c0454eb412301140b6f4b04880484048004781,0x4f0f7827a7bc13c013c3de5e7dabfdbd07fe]) (by decide+kernel)
def s13d6_7:=s13s 48 [0x101191a344255fbdf6cbf405f08098251a305a225f9e4044a7e4104041769f86cd123e323437fa36440876f43c40ff044adc6463fac9716ed97e881fe9bd64b8259459d859c8564b83b1430483b78fced644396c9f68edad90ed6166e7efb926c7e12f421ca24facd41da43f0c4ec2c7dd]
set_option maxHeartbeats 0 in
theorem s13l6_7:s13L6 s13d6_7:=s13g6 (s13h 64 318 [0x1ee38fa3d1688c24639b5a36a8d5a5975d35a35d0b7bd139ee3f475935a3590f57baf6b75fde88c79b447d1]) (by decide+kernel)
def s13d6_8:=s13s 48 [0x2241b69e842eba7ce223f20b9dc11260747a0c190ce856c223ef024863606d8305b1f7ad1dddb27e0fb060af568a3f085d347cb23d7088d90eea8883beb75a185a0859f83ba8fc40a397a4b51fd85782fc722cf47e1a11caf3b987f59972735ff17f3072bcee23f0ad8e4bc64684254304a182d11248405da564b81015f]
set_option maxHeartbeats 0 in
theorem s13l6_8:s13L6 s13d6_8:=s13g6 (s13h 74 336 [0x96adf7a48a488c9692b22b2369b6aaa136c6db5a5934463373b24d16425dce7deb44bc9e9128967a6d954dd909096848b5e45a2d15cfb465a2d]) (by decide+kernel)
def s13d6_9:=s13s 48 [0xe1809762867df76433e3b357424860afd7a171044a7c9961f846ccfd85fbdf077822509823f7be1075f873cee089086af49a6012d5fbf7747f04482357a4b70b4b0fc22267c4fcc3f82241f6bd2ec8fde784116a7d6923f5a3adcef29e8405dabe089909e840f9a7ce2a3fbcb7f041f39c87131fa20f9a370816167c3560897f,0x2558]
set_option maxHeartbeats 0 in
theorem s13l6_9:s13L6 s13d6_9:=s13g6 (s13h 97 360 [0xb21e48822912089fc45125eff7f241f283205ef268b68b424f2168abab96d6cb96d6962bd1371565f4b6ffad6948949c95f92492119249aa8ed2c8a12d5aaad0912c525a44247d6af45462b6c24644b]) (by decide+kernel)
def s13d6_10:=s13s 48 [0x10176c0b89e4f983c7e0ef3c9f3c28fc20e9f0e7adc21a797a60d1fbf774bf0469e5e92cc1e0c3f08899f13f30f2176c02b677f468b9abff0908de15b3bea3478144492082b60bb4fc207753e77f1fde5bf849cbf441dd5bad4c7e10be235bc877d0e08d44a2871907171f845a8a7d69e169a0ef63f080895f]
set_option maxHeartbeats 0 in
theorem s13l6_10:s13L6 s13d6_10:=s13g6 (s13h 105 371 [0x617650344741931bd77690342033c0340033a033603140324033e033a03305b6833c033a160cb80ca80ce00c880cd8d0654ea3c76fb6d355c19a05c6ef397683320330032e032c032a74b2c194018a019211fd1b5bd064c0648e8322031e03180316031403205c40c71dcda0c78ec18e33edd40c680c60d062ccfa0c500c4831,0x576b419a1ad069806940690e9b834]) (by decide+kernel)
def s13d6_11:=s13s 48 [0x4410d4f41ba9f272025abf74b7046a04ed3d0c2b3e7a56e59811133ff1262fc9aa15f4f46ce824f5fad7d0e429f5aea1c7d125e591ef8407da1c8c2d6c3f2cc08899ff89317e78b07da3d08dd7812431d036db301f61f75ead647ef3c20e8d2f3c4b65dad5c2d547e7876c8ec12ac70c04bb14282483c7df]
set_option maxHeartbeats 0 in
theorem s13l6_11:s13L6 s13d6_11:=s13g6 (s13h 96 371 [0x80037e037c037a3b06fce9b837c34de0de83195b81bc0aec0dd8306f0e835a34657e06ec196181af1a0d70d2b7037403720370036e036c036a036815dadb417a01b301792d960d980d916c1b12d9656e06c02bb374ab697e06c06db06bc06b8317035a341a93de0d600d58120d40583540ed8352035035b6103283b069c06401,0x29581c301c207d6838203]) (by decide+kernel)
def s13d6_12:=s13s 48 [0x17753f0fab5e599f7cf7ef08899f06ea0615050e9f17efbc29ebf26bcc4bc51280a94fdd4c6030a6e48be1f1d06fca62a72cc08898f7fe24c6c8b0bf05fadc3425f8444cf85f41313f4420b4dc1ea0dd47c5fccf09783753e17e813376f7c1debf061a04151ef841d123e1fe14c4bc39e77443257d]
set_option maxHeartbeats 0 in
theorem s13l6_12:s13L6 s13d6_12:=s13g6 (s13h 155 452 [0x25dbb719356e2ab6e2612c754d0494acc4f479224d745121f93710e2bd29d7456643f4bb5d16aaaae42aa2f68f7a6fd5c867a6e3d1cde44a44a4e55ed223272d3d6bcaa38d5da45d88fa2aad194749c7e8d5eb22d2f22a72d5519188c463595490eb2722aea52aae1fa2a5239709391a9cac8a8c8ce592ca3]) (by decide+kernel)
def s13d6_13:=s13s 48 [0x1103353f7be597ef7c2053d1a145a2da429e81430b670fcb3022267c30a9f029e814597ef9e11135e0dd40c2a0a1d3e2fc29e12b4bdef88357eb6545b1a3df1d2a24061489aff13f5b092225da7a1f557bdf2cbf79efbdef84988d0a25082285e1988d02a57eea62ddc985df7f]
set_option maxHeartbeats 0 in
theorem s13l6_13:s13L6 s13d6_13:=s13g6 (s13h 222 525 [0x439222f158ca6562438d1434915915551787e8494c74309291c84304e3915e886562a1db8be56e451a4bf2491848f6e1ddc542289315484fa55b753c8fab9c9e9469621b732a1aa285489c55e694b05ed30e2a7230eaa1ee5dc72f2c466a7e46a6e753df8f2197c49b8cbda5f1cacd42421fda2770a97b2a6524aa9b8f45a2d,0xa9658d6549231f129398fe3f631c538eb6f89074fd8e3f51c633eedc38d471660f2fb4b1dd52f8c7dcbeefd6db6dd5795b8cda19943f9b885556dc246525a7a3b711e4d]) (by decide+kernel)
def s13d6_14:=s13s 48 [0x881fa8d07148202a53f74e0236ef0202158e9404447cec3eabf2c8f7c203751a08aa1cb57e0bf06eadce561f9660406eb3e1152fc2226037430a8f8e6d7eb6d47de16f4fc50e119f5b5922115a7a1f55f9647be13e2340cd4394a178cbe02a51a158a17653f2cc08898f7c1babf143fc5f]
set_option maxHeartbeats 0 in
theorem s13l6_14:s13L6 s13d6_14:=s13g6 (s13h 263 609 [0x5fe8849c43156c97e42f0fdd194cd7f5dcfba3499afebbdd344406123f14f95e1226d334406ee6f22f8797d02c085f16ab7999b9d9f638083a8beade93fb2b57a48c38dca9842b23e22712d89ec58e34b1e9a5f2a8621eaa2c48209a8862c107668643c13f95243f10aab5b6cbb63d3cb5a69e8de7ba121375a42e5539e6ba31,0x10a4a838ebe62d117afd4ad0c39c90ba6549d0a4abc2b633285705d12969b95e838c4a05bd0ff42f118eba05b5734d1593ab6a1cc5655e397dd51fc9578ab15294969790e5069cbdabe66e5c1cafa22f948718d742b2fa8838bbb4b12672243398e85dc6a5262970b46db4a0c2d17f424960927f0849a5d66bfae8c]) (by decide+kernel)
def s13d6_15:=s13s 48 [0x68576113f2c8f7c208dd1c11b8d8d1c11b9e4d074e0f227e78f3d7111e3516e23f7888352c7436967c26aaba20a4963e7dc441a941b48fd104d56eb6f0e22193a7ef11050d8f1103f58e838a898e8152cfb865c12ecf82158fb6a192180bb57df3d11657c2050d1c080fd7f]
set_option maxHeartbeats 0 in
theorem s13l6_15:s13L6 s13d6_15:=s13g6 (s13h 257 676 [0x5d1c44d073e922554737e46465dc85ed2490b04c50fe3c57b44d629718d8555566e5edc85e25329bdbd8eba844962f728bc75c3a84a504e55bd121899c5de155d7178b201bdeb91785489caef6177f09f98485ca7be177309f39565e6a727e48a2a968221347d25a48dd92492ae7dc91ce465071179778c6c82649b5f4991623,0xab97c647e33f405090ca4c1432531f2d70c24125224662d34242aed3d58d579839f99e2c69f2771bf5d2cb47e021fd224eacab6843955ec75d610c46e35f14925851f5aef53e42f3a94a5898a4c8ec3af3229562331ad85e4a2428391991c536917bb4f50eb8fb181f0a9a3885c67e18940bd89759bac4b221f6b37392241134,0x6623272af119cd73771cdb9e72fd7cbc3]) (by decide+kernel)
def s13d6_16:=s13s 48 [0x25a8187749b883d02325fd665c9cdb84b5030ee93f7ba597af7422564b89791b22045b9a12dd09728accb939812d40c3af449a8fd5d2f6b25c046a7e591ee8446c8accb939812d5e89351faba09da7a597cf2a1fa8f4cd8e9d05762f842cc7b651e97b083a77f]
set_option maxHeartbeats 0 in
theorem s13l6_16:s13L6 s13d6_16:=s13g6 (s13h 141 749 [0x8f0c400c3437b4b0c3c0c38d7b4de59bc30d030c1a1858d0c2868612343080de5ebc2fc02fe0307030603050dfaf0bec0bf80c100c0c37ebc3020301030002ff02fe0de17e817e017d9af2fa5ebed85f405f25bd7db0be0b617b817b16c2f202f502f335c2f1042f43d85e605e605e06b85e405e205e066d0bc80bbccc2f1073,0x19201919cfdef39b86444bc2fe2da5d831d031c2c0c8160c840bf40bd80bf0b7d0c800c7c0c780becb6ec31d3a18e1d370c58378636062c06241bc31a031603190318031703160de18881870186818a818a0189818901888]) (by decide+kernel)
def s13d6_17:=s13s 48 [0x343a92096b6468f32412d25ba0752538e5e80aed640969fbee10f3f0e89e825c3faccb93bc1f2f0968935377ae596ef5c22083d056684bf408ca053d1b220425ca1e5d6ef7cb2fdef8474820f0742b3468232bfac9712f2ddb2207487970fc41ec159b097ea741199c7f7]
set_option maxHeartbeats 0 in
theorem s13l6_17:s13L6 s13d6_17:=s13g6 (s13h 220 759 [0x9b819886e1fa7fd1edfdab0cfc0f6e19f019e819e07fc33815870cc00cacb7e8674067206701b8777b7db2b066e76cec6e1c33603290328155cbce0cd40cd00ccc2fa199019881980197819716c32d032c032b0dc32a2df43293a1941d37b6d9786045b0c800c90370c041e70c9c0c780c00b619301918191164ee70c940bfc1,0x1af01ae81ae01ad86e1ab01aa01a781a6873e0d68e9d383590358035703560dd0cc1aa819716c3543a1a30bae0d4c4337386a41b86a206a0069e1b86545b0d380d34e86981d38dc345034439d52cbb60d2c0d280d240d205e3068e1bf434603450dd1f9fa6fde70d103754f06861bdbb66ebc6e9ff0d080d04370d003fe19c81,0x1b301b299cbedf65fd6965e72f0c10b7d0c0c97f436425f2fe9b866c74dc386c81bd5fcda39786b606c606c41b86b606ae069c06c274dc35b0e6c1b001af8]) (by decide+kernel)
def s13d6_18:=s13s 48 [0x293399bb0591f09aafc2925d82558e19f51399b04ba06845f08598f70bf6ca272f61012e8fcb3025667c23e836d42f2a13357efbc2529fdc08afce0d7a3436b4102a7ef9f78b35e095405fce468f3ad9138416879b0feb32e429c7c2f38be704352d2c8f7c22562096de46ac2025c825a20f7f]
set_option maxHeartbeats 0 in
theorem s13l6_18:s13L6 s13d6_18:=s13g6 (s13h 185 797 [0x41065c2999a3d308bb61bc81bc03776e1969d16984913bb70ddc170cb0f9b70dd80cac20832a1a3570dd8762e1ba92f2e5e2612443b6d2c3740373037217f5fddd7fe9041b803cfa457492ef436e036c061b781b681b581b701b681b601b5819c81b30edd86d44fe1b4019c01b281b38efb2f77e8e7f763770da018c36725fd1,0x373038815dd86e407efe1a093fbbeb4abafe19f0f21bd81c29ec384037e2dfd867e067a44870606f85eb838213e1ae019e1322e9f9fc3813da7c37f033f17f0df80df0170d6c3ff533fbb0df8779f6e730d9c0df40d640ce8c90df00da8186b06c8b8dd866274afe19c81981f21bd819c01bd81bd01978ee]) (by decide+kernel)
def s13d6_19:=s13s 48 [0x1017c1ded91a213903bc98284c306c88076a9f8dbd085680974508611426997c20e36f4688568097450107468c2284d33fbdf083d641d58fee041d1f5bba0dbd029e9592e073d6e36f1fbdf0839fdb073d3785615ea07e8020e8fc20d0a5e8039e9b8c95b22b25c46c88116ea410d269a3d09ace2c7df]
set_option maxHeartbeats 0 in
theorem s13l6_19:s13L6 s13d6_19:=s13g6 (s13h 101 795 [0x39415d4ecaed65f165e7fa1c981c9830e4c0e4c1871c66dcf3ed0e40e8fa1c91d1871a0dad2da587244b8e5fa1c899cb86de0720672f8e3b78e3b61c7974655f67c7de8c38e336cb871a0718661c701c681c6198716071466dcdaae1c49986d85e5879de5836b038a336871266c0e6b57f0dd00d040d001]) (by decide+kernel)
def s13d6_20:=s13s 48 [0x4a53fb813c1f3e5f50fdf3c25e5bfc0255079fac8b7d1f86855e149f09d964fd64bcbf7df6012e816d1fa804baec4123fb0af50bb145f845bd8564b825b45bc9fbee4c501b6afc252af0d7a64309802fd320f36d9020b4feb32e35e83c263e564c3416fa109d09828f7eb2fee17c1de4c34685be7f077b65f]
set_option maxHeartbeats 0 in
theorem s13l6_20:s13L6 s13d6_20:=s13g6 (s13h 106 917 [0xdd8b8bfb17f6ef36a8b8b8e5fee7d97c630f8f848c8bf7df5dfd87e6d0f408a47de76c53e39b7adcc63f7d2c7bd1eaf4652ece1cbbb19cbbcd67ad3d1ac435a9a1212e5e2909129577277ff129577270abf455fb6c7ae36157]) (by decide+kernel)
def s13d6_21:=s13s 48 [0x2005da82082d1f0d0a7e80233e20bbcb72f781768fd005c501b1202558e19f50119b70bf74a17b09599f1b8903d412abf2638044fd81fdb5667c17e0f54fde784378ad6b27e591ef8410aa2e04347a13f8856b2dd6fe1f83d6b2ee2156c8fc26acf8524b3361354fc12ac70cfa856c21663dc27ea0233b2cc09599f08ff87f]
set_option maxHeartbeats 0 in
theorem s13l6_21:s13L6 s13d6_21:=s13g6 (s13h 120 932 [0xff179f3e4afe9fef90e6f574622fcc8fb17fdcceccb8cca7f645fcfa31d99749991d4f4abc65f118aca412af11e7d5e0708c8bf01946afde38717d55abc5fc70e33d197fb2f0fde893da3ec7d4cc7222e53d491f62e93ed4cc232929f4fa998654dc22e3e8a7c71f09f623]) (by decide+kernel)
def s13d6_22:=s13s 48 [0x75a5fd6536bcdbd8417582fd3f2c8f7c21036ef2380db210a344232fcb302036d9f210a108db22c202fcfe0db3d3a7a73b45c3abce725b966046ccfd85f9e942c29e86adb23f04ab1c3262e1422098ed91f3d1de4bc210b53eb8300d097bd1a1b0a025d1406851a2ea90684eca8fc12ac70c04bb1419004907df]
set_option maxHeartbeats 0 in
theorem s13l6_22:s13L6 s13d6_22:=s13g6 (s13h 95 956 [0x1a30f400f3c187a2661e81d4eb3e879e5b983ce03cd29cd4f60f30b773655c597da7717d2c61e601e596e81d9976e60f28b770792743ca1a1e48dee1383c803c703c51a1e40d0f1c6db983c62ddc1e201e3030f14687880edec1e181e081e001e101e099878207803d5dfab3b7f5745c6ee5c6d6965877e077c3b891]) (by decide+kernel)
def s13d6_23:=s13s 48 [0x2b2fdf7de5ff237d81d6a3428140a4d846881e85f32fc3ead7be7bf78467ef3392df60b33e2816c9fd83d4a5e7455b98557674345c5a7af9e2eb08d7ae253f175de55e59811b33e2eb04ba5ea0bb2cc08d99fb082eb06ea022ad901f55f9647be1017e83ad073f1fd6205fde5b9cf43f2cc080bf6c7df]
set_option maxHeartbeats 0 in
theorem s13l6_23:s13L6 s13d6_23:=s13g6 (s13h 182 646 [0xc44fe1d98aeae377d77770f3c187cb87020766076807c266d970ed00e7ccda121f001ef85c6578c87bc14383df0a3c32e33b8c3de0a1c3772957e7ddfc3d703d5024a4caf561ec9ec3d403dd0643dc03db0a5cb4e0f4859b2bd587ac2bfa1ed19efe1ec9987b05b0f5cf7dccb0f58e87aa07a807a675a1e916da21e881ca82af,0x3f903f73a1b901f701fc01fb8eed0dc80fd8ee6ee1fa81fa0ef987e66feefdcc3f2034103f103bbdb0fc00fbc187dc068275dc3ed07d687d8343eb0b0f240ecc187d407d207d0070207be07a25bdd8794078c3b187023b87a00c3e7061e1d981948efd0e380e340f94cc3e103e603e403e53368c3e433687c607]) (by decide+kernel)
def s13d6_24:=s13s 48 [0x28bbc8b9503c8afcf1f797ab930b911f90c5085e83a1426597c2e243146885e1714687424171265a2e3cfc6523d264afcc2e9d82558e19f042b1f6d432430176c0778467dc2fdd02158a17b095982cc09799f1b8a0255171abf7be1716c8d1eadb210c47e1f557bcf7def7c2587f]
set_option maxHeartbeats 0 in
theorem s13l6_24:s13L6 s13d6_24:=s13g6 (s13h 152 927 [0x401f401c3fd3bb7e44307b43b570ff097970fec187f207ac2bd6a0f54dfe3e1fb01ea01ec9ec3f8061e981fb98fd1f440703f503e715e30fd077f6d6c9d880c080a080808061e4201020082000dd63c83f303f01d87da07fe07fc4fbade1f601f581fc96f0fdc0ff40ecc0ff00fec6e9dc359aec3f62de1fd07907b207e23b1,0x747d1f462078310340fd41038f62069ae20682069ffc40c061fa19b440706d867165cbf5e2031d5710100f74102cf61c40310dcafb7e10080fa843b07b8076808144ba7c40103fa03e903e213e20409f43f07b6079c571840003ff2b9c20481ff01e682]) (by decide+kernel)
def s13d6_25:=s13s 48 [0x2f887e109b2cf9296b27e1099a9f5ce83a6817d482525e946885241293a4a347ad20949d9d1f825d808562860575921570176a081af4fb43af45cd86bd0e8e3f0820543e13555cb37c2929fb865c12ec50cf9663dc046dd45e439a8fc26ab75ccafcba3793d2c9f70b71ce82551a07c825505ce3f70b707cde45cbbf]
set_option maxHeartbeats 0 in
theorem s13l6_25:s13L6 s13d6_25:=s13g6 (s13h 144 1040 [0x235613991595e39f462128fb635cc5fd848ddab96f865e5f5cb8c2dc79757d712d70c645d88bfb5696258bb591591175b9156a13ed5ed3976176ee2d152c5a320f3b1ab477bd92e28f3758a5c251e8fefe5252efd39e689dbbc810bc5ec792257375865bbca4fd1cbf9da5dedb28704c7c6449c66df463af8f65141bad1eb7bd,0xb1c]) (by decide+kernel)
def s13d6_26:=s13s 48 [0xb204909f6835b2105721fbe7842ccf82551c2fdb10edbd080c867c35a82b91fdf3c21667c12a8e17ed87660bb6f445e81f1277f080bb907cf4c2e86154fdc32e097602158a1815d648602ed9f7011b7042a28ac9fbcf0811f4f97ac7e4c95bae85173ebf70b71cea03e53f080dd67c22b593f0836d5f]
set_option maxHeartbeats 0 in
theorem s13l6_26:s13L6 s13d6_26:=s13g6 (s13h 113 900 [0xcc588940892088a7bcb108ce88903b1dff4fc4442ffc97ba5f444704460b111410fcec9b844404091b08e2efff4621f021c84e79610d810cc9bf07f20884087a7b1788781e7843b0f4c1c3ae04410440043a2629c3087e139eb8621f021e821e021d821d021c81d213221c021c0ee3a9ef49f3fd10dc0e1eb021b81fa21b02af,0x125ef7fbdb4762f3bff47ecfc4482ffc91a4bc227059730ee889a0898088e08964479d]) (by decide+kernel)
def s13d6_27:=s13s 48 [0x1a10893825ea0abc3f7cf2cafb804ab6e21141578fef9e10b33e0954705fd804bb5e16d208209415e87e10b31e095470bf6c097042af61057a9f9627bea022067c0a143f083abef9ea0b2be1033e804aa381fd4025dbb1428fe10b31e095470bf6ca02baddbf7087afc3a287b15e90d56e7af2084337b]
set_option maxHeartbeats 0 in
theorem s13l6_27:s13L6 s13d6_27:=s13g6 (s13h 208 1097 [0xeeab4b94b8cec55611941190d746b3ee38bc68f8fd1b6d846327a1188a8f16230822f822e02e22d022a8229870e762309d11481180cc45f03fbe88a21c7845e045d045704540450045c0e0c22d84de188ac089e08b41b88b225422c01fb186115c1158115444b4ca55d0e22a022986fa94c8452045115f1140113c1134111301,0x4b88c608e027e556774d747ec3cd5d11ac18bcf4238913efa2351988e036c3c588de08dc08d808d0361a5c46715c46f1b1d988dc0bc46d1b2dd11b000c800b011ac6c708d408bc08d208d000644e43116c119cc717f44661a7c5566cf4bcba7d3faf2e4b6188cc6be76fad974f8c4641a9c23182e231822e0ac66d367e2311a9,0x23b0efdb7df7df44751a239823982390d4e11b8117c6bb374e108e808e608e408da0cb11b011a0118c69308e2]) (by decide+kernel)
def s13d6_28:=s13s 48 [0x78a050ac02558e19f5015d66deb843d3e1d143d8a7486a973d7a10cd1b04ab1c3012ec50cf90ed9d0adb0f66a902e363a0d6aa40b958e857321804ab1c3012ec50cf8ecd9d7cf116a81762e963a117a817623363a0f8abefba0bb90c09aa052503128fbe78254b33e0f92082e74fdc165f]
set_option maxHeartbeats 0 in
theorem s13l6_28:s13L6 s13d6_28:=s13g6 (s13h 182 669 [0x3e094611ec4a72efabf1210120c5df0904055c055a08f42ef847a04811a4c5f890008fe088808fc055c08fa05583498479047c1a4c23c8b26bfe9464a708f657e23d05f88f208e8074c0550054e08284fe1f6823c01540232822702398237823082398153023b8209023b998820081607760c4602da2b8b104811d80a8c0df81,0x93008aa7b125c0b340e24b0229824a824a0af89260924092257e2470b7612340ffc2fc48b19ac24407a6f789240922090c09202c1bde2270b96123c123812345cb091805660564337abf5bf2e599ec24582240876122812240acc122067b2e184870bf67333d848304841de93611f40ff811fc49f341bde2430242823d824082,0x23102459386127c5b7093c33f99fccce127468308c2070ec8125c125410e81270f622f81fd8762059a092808b809360934076027c49804960493045a049903859a05aa0]) (by decide+kernel)
def s13d6_29:=s13s 48 [0xf6e0642096217461fbe7847d839d50254286c740f950254beec742e7502545d2c1ed55f7009565dd084587536071584bd538171b1e38157b009563867df3ec2812e14363a0b6825d8e8412a04b88cd804ab1c33e097042b362bd412854a0342c7419f60715809563867df6c12e650105ca7df]
set_option maxHeartbeats 0 in
theorem s13l6_29:s13L6 s13d6_29:=s13g6 (s13h 243 1160 [0xd84b1390c25802501c8612bce2f72184ae2e4ca17cc4e36d73485e2568e46d712a03890200b021b095838d84ab13e24d825508509526b8bc4a8105c8d4b9c393e89245cd09483a3b57c84e6ab7bd7129cd636bb559cdce4e129873f355b5c4a304a505f35393b5c4a404a31cec7464a887c476128872709420940717888dc561,0xc3f897e6b8950097c0bc4a41abc25e025e825e0e16f625d8dde12e8d7f0972091a091c7bdb83c25c1afed7f6a79de42612d09684b53d872170fe256025102e1e25b825916f21f11184a204b004af03c8ec25b9eda3ce4e12d8713096a1cf8ba2bf72425a0d1e12ac1284d77176ad84b3354dec4b21a3dec4a10c2128099d576a,0x5a2619290986099e099c099409924f426782669ae26703f899a34984cc0389687744509842098e0c81e12d41270d76937be0b0996701bdcc26502610d26132013241320131c125c1318f6260893c0ee0b098a6c984c1364cefd932c9442621d9155294f426183f898409823bc922c84ad04a3342f7aed5e1300e0f097e3579c1,0x1059f]) (by decide+kernel)
def s13d6_30:=s13s 10 [0x174a3f3dba012ea0a4d863a190b06d2a0a492bd8f02924b12c7df]
set_option maxHeartbeats 0 in
theorem s13l6_30:s13L6 s13d6_30:=s13g6 (s13h 20 265 [0x7439b8787104b87875207da082e05d007ae6fe175823c01758175817399f1]) (by decide+kernel)
def s13_d_6:=((((s13d6_0++(s13d6_1++s13d6_2))++((s13d6_3++s13d6_4)++(s13d6_5++s13d6_6)))++(((s13d6_7++s13d6_8)++(s13d6_9++s13d6_10))++((s13d6_11++s13d6_12)++(s13d6_13++s13d6_14))))++((((s13d6_15++s13d6_16)++(s13d6_17++s13d6_18))++((s13d6_19++s13d6_20)++(s13d6_21++s13d6_22)))++(((s13d6_23++s13d6_24)++(s13d6_25++s13d6_26))++((s13d6_27++s13d6_28)++(s13d6_29++s13d6_30)))))
theorem s13_l_6:s13L6 s13_d_6:=(LA (LA (LA (LA s13l6_0 (LA s13l6_1 s13l6_2)) (LA (LA s13l6_3 s13l6_4) (LA s13l6_5 s13l6_6))) (LA (LA (LA s13l6_7 s13l6_8) (LA s13l6_9 s13l6_10)) (LA (LA s13l6_11 s13l6_12) (LA s13l6_13 s13l6_14)))) (LA (LA (LA (LA s13l6_15 s13l6_16) (LA s13l6_17 s13l6_18)) (LA (LA s13l6_19 s13l6_20) (LA s13l6_21 s13l6_22))) (LA (LA (LA s13l6_23 s13l6_24) (LA s13l6_25 s13l6_26)) (LA (LA s13l6_27 s13l6_28) (LA s13l6_29 s13l6_30)))))
def s13_x_6:=toC256 s13_d_6
abbrev s13L7:=LevelN true s13_T 7
theorem s13g7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s13_T 6 53 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s13_PM s13_QM s13_C16 s13_x_6 Wp hs=true):s13L7 Wp:=levelStep_fast (nx:=s13_x_6) hs s13_cfg s13_l_6 rfl h
def s13d7_0:=s13s 48 [0x15057d174e170fcb23df09297e2550ef894cfc4ae1ef0ac9fbee21306c8897e38a5504f5ef965fbdf089592e25e46c8811121e4044afc1829b17b417f2972f5a0a2a0485721eec081c17ec7eb8222b73dc9fbeedfdfbd45c8efd72a7d]
set_option maxHeartbeats 0 in
theorem s13l7_0:s13L7 s13d7_0:=s13g7 (s13h 269 53 [0xad6215276ca421b9c693252a72beb1a596c85752b4666df54492a949dfb7f665a18a8b2676ca5a6ab54d1a9c7c95d8fdaa126ae5aaf76ca4a1568a3ad72133c5b2908556645548215e855315f71f976a0a7a843f76869c55551215a75519c7ae3d5555571e512aa9beaaabd155556acfe8e3f5f1555c79be2ab8fd7c59eb9a9b,0x2962cf0ff5ac7eb248bae78a6af5924a4909444e29ccebf95f912289d51e591f46c5319912895e727df649ad62b7245184511b6a85535f9362a92332cf4d559d3f716aaa3b3c69c5a2aacfe7c15513c8b49d5050ac8aae5ad49de29c85a6251f922a511549a95]) (by decide+kernel)
def s13d7_1:=s13s 48 [0xcb4281ee53f2c8f7c202cd0b960ebe3fbc77059b6419580b18fd12dcf102cf627a591ef8446c8897fb0172bd3ad83de82ff8fdef965fbdf089592e25e46c8811121e4044afc721247fb417e0b3405caa5eaeac152ea51c54161420d826880afbf]
set_option maxHeartbeats 0 in
theorem s13l7_1:s13L7 s13d7_1:=s13g7 (s13h 170 217 [0x33ad4a462acf12ff63cdf44bec6fe395555394d245489cdc7b7821094c69d122fdcaa95894895a554c25608626a7245548a4f3f4fd53215085a4cfc6d21467e395486ab36f88cca3eadf249542ccaaf71e4fb8aa4367d4fbfbaa921875a15ccb248aacfb3c75af715f7555c924873e084bcc4b15a715f29562457367aaae3c4b,0x11e6d9e7a667eb99154d655646bf15196936b]) (by decide+kernel)
def s13d7_2:=s13s 48 [0x1b0fc25e1df21c80818126c818b0131024893f7be597ef7c22564b88d9102fd324e57a243c8089d88bb50d87b3473602ed176605de17623f2c8f7c22ff92ddb203d53c24e5ffa5b9e44880c14d9417abaf041f027f0bad00cf0a015f7f]
set_option maxHeartbeats 0 in
theorem s13l7_2:s13L7 s13d7_2:=s13g7 (s13h 199 218 [0x4f4d60af00ae807080ae00ad80aa8d05280568056403e84c13f0158015717f82ac01c002921b05540550054c0548054403746829002a0029e01c8342414e014d01470141014c1d827c0296028c539b0528052405206828e028c028a02885382865382843414100e435828053827e3413e17f81ba027a1b04f06aff1a747e3cb,0x9ac18413efc18315eb05a006084fbf6fc3edf82f24a40731a1357fb417825a06040394d28180017f017e017d00e31a0be00bd80bd00bc80bc00a086c177017601750241741a0b999f0f82e602e407f7ff7edfa3d7f82da02d801c602d63416a01690b05a02c16701661305940590360b194facbf0388058805840580057c03ec,0x1f0624d69eb06440620d60c800c6807e80c3898320031e031c031a0c18d0187018c29c18b018a0d83120310030e030c5b060c0614dfe0c19bfc17203e0c1]) (by decide+kernel)
def s13d7_3:=s13s 48 [0x1647be112f27246cbf648f7c1ea9e11324249c9e9110225045a0bb9204482ed03e6176e00890b0a175c01127bb4fcb23df088d91103050ba67efb877c0edc1d842b25c46c8817f395e890f2022472fddf0809f86cc7df707f812c81d8bf]
set_option maxHeartbeats 0 in
theorem s13l7_3:s13L7 s13d7_3:=s13g7 (s13h 231 402 [0x3e2d12d55554b1363eeade5f7e7dc8f7e24f52ad21f6fd3279967a95d918aa38dba91d3b4887e245552455488c6de4c9cd2896a629aa589b12264e126962609a214712a8b24d9d1a5699a16a9448529b569288ca562d58874e91144790d34511e41fd62aabad4b2555369555f210f8eb4d5557593f8f0cab1224de554a30aeb1,0x2972418554ba153c8ca34bbf3cb5f7e7919d902cfd3a5493496a67d0b7e1f6fd3f4291acd13432aa35eed369a69d7b9d49266ab8a962aad157625ee24b1c4b762aa8c61a7d96aa61f19094]) (by decide+kernel)
def s13d7_4:=s13s 48 [0x1a98bfe4b76c8c910203d53c2264849397fe96e4d540afa1e2d1238881f69f9647be111b2220fba0e8c2eec1e241e1c7e113f79392fc1ea9ff08992124e4f4888f2056c07740bc408d40224136c7e90227c772051a027a0911201121f57f]
set_option maxHeartbeats 0 in
theorem s13l7_4:s13L7 s13d7_4:=s13g7 (s13h 340 369 [0x76ad046e046c046a04684c41150119810d14e1110d0778d60ef011301190118811809845e045c043c045a045804560454037c02e63c845207c2281629a82270226022502240223021a02221308840880087c4c21e021d021c021b3308685aa72f73cf37d237f042a07fdd3d610c810b8b92610b898430042e042c5b085407c01,0x49e77fac25502540215024e03edfeb09340928094c0948f7187e79609440940b612583093c09384c3e125812681f84987b8496049404920490048e048c046c048a04882755f83bc044e0440042a272d34225021f022602431420908529308bc089008786848204802b847e4b847c047a0478045c3423b023a15208e4088c08e0,0x3d013c92e13c14f09dc09d8a7184ea04e804e63b09c809c4c7e709c0e84de04dc04da0c26c29c26731ed09ac09a809a409a0099c26304cc04ca342640263026202610c0ccf095c684c004be04bc35584a203ec03ae02ea63c9ac60e0974560fa812e16c174107c8cec7b3c98c584b604b42b0964096026304ae3beda51bad8f8,0x7dc070005d80a980a9405d00a900a8c0a880a840a800a7c0a780a740a700a6c0a680a640a600a5c5614b01488138014a9d09a0096068528742930292027002910290028f130a380a340a300a2c47670a28eb49e8e14481440ce1438143014294e13f830a10193c5c2830282074f0a04570a0009fc09f809f409f0e709ec561,0xad00acc0ac80ac40ac00abc0ab80ab40ab00aac561550154815414f0a680a640a480a9c0a300a180a0809dce708d]) (by decide+kernel)
def s13d7_5:=s13s 48 [0x102fe14e57b412d40c3ce40ae86ffe0df3849a8fbb7f7eeea72fdc9cfa08d3f68277393d7be597ef7c22fef2ddb220f48d08dd065fe909b20c360c3209ba01f55fbdf2c8217ef7c2224681ba81854143a247117c46829e812b426ba27f]
set_option maxHeartbeats 0 in
theorem s13l7_5:s13L7 s13d7_5:=s13g7 (s13h 428 693 [0x693cfa40951c47f671e8b614c35295661194b15159b49e39175aa912a4d14f5617f43fe849e28e2a492652d625d67cd5559ea6e555a219ca7aaaacab8b22d489e53e393237965ca72e175f48d855764a23a9ca17aa02ceb3ad4bd2693daacab4fcd55af3b14c9638b5f0c355795896a47cc55f3b4555462bce2ad54f21c054f5,0x7679b3b393c69e24bee713697667ae4ae1ae8885c4e2a3a4adae4883d21e2eb18b8cac4e711d4abcf52c8ba4c97276a329ab6a23f23938af3c47cf11af3fe4828ea7ad74d675a5775e50aaaa93aaac5189fc5562bf2abf9208ba32933e9224a97a6eb5c355d5959d0feaab610ea4a4fbd764aa626407361ac4e655e4baa20f2b,0x97a62ed594c3532f5498280a6a5885d88cbb5297a7e85d871a7153634f5cf58b750d1e3b9c55554d3cbce8464f72f59551d555ad3c554f9c97e5b343d86dc37b9d5579cba4685d8aaf3924790aaaa9c98575e2abaf536a87652f3f7b5ea667f30a9b13572aada1b9eb2293522722a4e2a92b29d48a93f69f5e6367155296754c,0x15da84dd4d42aaaad293e667495943c51a15]) (by decide+kernel)
def s13d7_6:=s13s 48 [0x181c7ef7cb2fdef844ac9712f236441e10f3e1e09428d025cbc053d0f7e04b61592e236440bff0995eef83bcfc1863e3b51380634fc20a1df0838564b9097efb873c1b22084bf19287f421a3f7be597ef7c22564b8978a7367f]
set_option maxHeartbeats 0 in
theorem s13l7_6:s13L7 s13d7_6:=s13g7 (s13h 417 932 [0x9f094f5a57e552ec55e724d24aa029ab3a5509dacdb8aa93ba51d615d50bb59c9b726871d4da3883c53274fc3575714aef7fc7268d256a153f7fe78cbb513e3a3bd71645ad715a16c71c976a06180a821e8ce58579c53ac7c9547762e9573bd5d969d8bcfa31d495a5856759c65e956ed514ec69eeca267589daa2b124cf0bb5,0xaba55caa15c0b5ac4ccaff9758accaa8c8a62bae6c72bbd79eccaf5e1d69ae78569f0a56b73eff8dbcf971dad3d6aab765d7133372450afc904510789242b4668b4bbbb9decaefe159759a7bb4452b79ecb8d52558e5c5dd220b5c4ecb399d8c2ab9abf869e2aceb3129878e6d5975cda93ac556cabad4a54f2b119c4ce2e38b,0x4cff56708b9cb4ccd48974299ffc107f04abe51746b7f79c9e7dfe9e5d2bcff638ac8bb47f1f569e856393b9a8e2317764e6a79459e6556f22e34fc9cc3c6527907e622f2f87ae621e313ff121171fe947f1ce2256e5f86398b45c45d8dd98d3c569d5e55d88c28fb3d3ce657551d647255f9d84c38eaff2452659624a52c1eb,0x1286b837bdc3b5abb9a45d4a24979d6512b984920f1739c915]) (by decide+kernel)
def s13d7_7:=s13s 48 [0x3a6370147807d57e591ef844ac979393646ac21ea505d6809726c0dd46817ed91a06da1e9d0f4a4d82c29f844fde5fb6649f3d18216807a817980d08fd0044f882c2f120e481b11f9647be112b25e5fa007aa7ddfbdf07ab6415a86842a0f57f]
set_option maxHeartbeats 0 in
theorem s13l7_7:s13L7 s13d7_7:=s13g7 (s13h 456 1073 [0xe993ca5daca5df2490aa70912183c48dc2e9ea5f5c196e0c24ee698952c95cdc9cc8a94cf5995f9cdc72ce2acf8e3d18ada1b55d68ef722934d45f1b93ff5fc9c8beb22a929cc8791db5ec8a6b2b3325c6208921970333b8199d6e7a298a654610f67f0737dc79a639a7b2dd6551700a84c3ce455ab3aa9493ee4c36daec24f1,0x15385558a01ac2291bc984aea2ffd10186aacc5aaae0ecacecee80b4078736aab1547156534944163873fbac0d846cdb74733ccf9fe38551d5b0d2b1999f673558a352faa0d7eeca769db8ede2e0fffecb7e6ca32ab4dbefc4e2d623d4ded277ed9542783cd1edb2b38c47bdc7f7e3968aef997368a948c9cf7346853d6232b4,0x429d779bb3f27529486ed668e0f4370dcdce14749f8909884df255674a023967557d3f27163a8454e6772bafd455e7e5568ed689da1c71fc7d4c554712553389eb955578227b1bfa25c92e4671db83c99c4d64a8553177526b93659b58ceeb96e5591557688e4c4f2168491588bc3f9409dddae4d909998cdcce398a878d329f,0xd2a78c83b9c4dd918ca529d8d0d1239356283c6a2e4fb6cc8190dcb516d9c275f3c5094a545595edec688fc9f4ab742b1e65dd31144d2148d2d47fb25acd4c27fb14e866a9da8695e9ca54967f7124abe2455ab0]) (by decide+kernel)
def s13d7_8:=s13s 48 [0x58be1012a8d38208097470202151a50815d20843b46a420ecc8202ed01f55f9647be12b2047c177a55812a84df0ac0dd41b685626ca133404a47f70227c35e01e2040a3f7be597ef7c25e41b885e3daa397812a817b0bc14f421e85e30ca0afcfc13e1df0b8bf]
set_option maxHeartbeats 0 in
theorem s13l7_8:s13L7 s13d7_8:=s13g7 (s13h 536 1237 [0xb013409f1952cad3547136b338b7f6c34c9e2d5436618099379dfae54744f9a56e525aa5435cc4da2449ce44d5ca993c4787245822871a58dac28e993c4389d822b70f4549c5622a719b945c8ffa3012c6393a8fe2b6facdd1eaa38abe7eab1d63a7f4575c34f6da9bddc3ac79fad3d6a4ebace23a88dc810a93d29acccb65e1,0x925654826691eba11bd9b776d0f793964b5f6b082120ac65be549d03cba67aa31c4e281e5d32aa3d4108009c0e5271c9d38af64f4904497c9b1d3991bc8ddc84e565313c53979e4e7ce5ab0e3f4549c9c56d893c48cdd542b0d60cceb8e6ee67e8b55fca99d5906caf657f1d985549d786c3ffe026c694738f2b19549d3795fe,0x2accd64fb0a4acc37a56d85ed0302140b410e00a005da953128756bf36190fc1eca62755c9d9dcb5f383edf938aa944ad1f76ed536cbbdadf4604d004340334d7c56e6b278cefab282160b43feb62d4c27691eaaf8239b363f73ebdb657b2ed966d7f77397d0d925fc18133010c00cc358de793f87082140b7f329ebf3344e51,0x9328f29b7649b59c0ab82bd3840ad84ea2f01635ed733432219e62553c55641b55cd2c3165865fc3524d08212424ae2f2774cdb5aabba57528bc92c4d659876b4d8ec723ad74cbde15474cfdce54b8cadb3accc4c89651707a919a0d11697702160b410f00a1102dac55347975ca8ad7194b2e642e23710d8fcc84e43304b379,0x88c47e4979d954b383962c491f4994e9b5ff39c27cb7fc742a9a917a64a7c87e47b259ba4aa46942cbb6c79d28689e6670ca0ab18e36911188dc4e5665696659bf751c548cdbe9c702b00db05702704400288588a5a09f6882c24f641b22b923c335649b]) (by decide+kernel)
def s13d7_9:=s13s 31 [0x9920c2e0c2a0ef27e10026a82f540a4a0625036a593e1004d40bd405240624029c032c52190fcb002551c2025d010a8a102ba843b49083b3405d97c2164f]
set_option maxHeartbeats 0 in
theorem s13l7_9:s13L7 s13d7_9:=s13g7 (s13h 330 163 [0xca818580ef80c202ca02bf02be80af9ef045003440778164c4c592015e05910590058f0113058e058d058c3bf15f815f4150c161cdfe29b029a82c582c502c482c4018502bf02be82c380fa00f982c302c280ae82c202c182c1008902c082c002bf82a182bf02be82bc82b802b582b182ab82a8019c0184829f829b008883ad3,0xc158c16c816c4178b60061c0ab80b5e262d701de02d682ae82ab82ab02d602d5818a02d5027a82d482d402d387f8b4c0856077c0b4e0b4c0b401ff0c340c30044c16941690168c165416200580d7045402981540168816840e2d0021e87f938b3e0b3c0b3a0b380b28049e77e4e2cd82cd02cc82a2029f829f02cc02cb82cb02,0x2e582e502e482e400ae82e3898b8c0aea0ae00ade0b8a09ee0b8a0b880b860b8406280b820b800858077e0b760b620b500b42062002bc0b7e0b7c0b7a0b2e0b1402c413822c014e08340ad60ad409ec0b780b760b600b4e0b4c061e0b2c0b1202c20970096c0b740b7206300b700b6e0b6c7b1570169c169816d416d0044816c,0x15e811040f0edc0f40156c274c215016a052e03edf8af8264e278021701e1018e818e098ba80af609f0261e1cc025682e999863a0836078202300ba43457a01720119130f823006362618d898ba273f5a627682bc82bc02e2821681e002de02d902d482d102cc02c5808b80540290028f82e802e782e284e2e7018c02e682e60,0x4e28e8269019302960ec4d1038b05de052b05c3c326049f01f003e99fe2ae04e2a19df89da09f40860078a064606420af80bba2627c820d02ee01e182ed82ed02ec819182ec021781e20190008d02eb82eb02ea82bd89830a02366ff0468]) (by decide+kernel)
def s13_d_7:=(((s13d7_0++s13d7_1)++(s13d7_2++(s13d7_3++s13d7_4)))++((s13d7_5++s13d7_6)++(s13d7_7++(s13d7_8++s13d7_9))))
theorem s13_l_7:s13L7 s13_d_7:=(LA (LA (LA s13l7_0 s13l7_1) (LA s13l7_2 (LA s13l7_3 s13l7_4))) (LA (LA s13l7_5 s13l7_6) (LA s13l7_7 (LA s13l7_8 s13l7_9))))
def s13_x_7:=toC256 s13_d_7
def s13_d_8:=s13s 34 [0xfa9fbbe58083f77c20ac2e0bc3906c1904001ea3c04c2109c3d04403ee0f0480112018207024360a00166017215094173f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem s13_l_8:LevelN true s13_T 8 s13_d_8:=levelStep_fast (nx:=s13_x_7) (s13h 724 53 [0x555368fb4bba154e9c55758a62b4eabae5a362aaaaabac9a8fd6ad291d535364d0d38c243a96b1555555479ba7569628eab214d758a3cd8b04aef8d3a38ab54c75aaaad39946c551e2ac51c4a214c75d389b46c5555555559e26f5f54c575aab3cd8ebe2aad1e298aeb55a7537d7e4d8aaaaaaae3f5f136a98aeb1a7555c79b5,0xa7dce2aa6d05c2aaa893955113995315d62715389b77c555553555d6ab122aaab325d224c93f5295c59d096584d8a915a9c91c4fe2fb1958551e2ac51d32fc75d38a9b5555536cd5058978446e2e30eba7554f58aa74e8f154ec236aaaaaaaa9994d97344f636badba192869c7ba527f0a62a8f147157ade224b0a64d53aa9b5,0xab3a62a6c535cabe915995a38eba715369eb15a7579692c90a629eaaab9236989818dcc8de51b0aa949c8ec4abadbaf7afd4992f898c7162789b5130aaaaf7eb55d5d111f8d9ca9ae4a94ef5a7eb13686e155a4b4a21317791e8e2a9d38a9bd629aaad3a91593115b5d909b1d6aaaaad3ac5c254d569c4aa55d7115f5e112b8,0xaa4511525796c5e51fd91adefb07a9d7591429893f97dea6d30dad563aa6b0adca9cda6279643b299977caa51244b53450d6a44162df19f933ca4e5d32a6b4fac5dea41e53690614d665124752431558c2c6f58a1ba9c5557e50a449720fc95556d444e26b1778d0c6ce3af1eb907c8f649f269954cafe2490a4485758ae43dd,0xb35b84ca34b9e2aa994455255cf6ca4ad2bba27b1718c7c736cff5a7f97dcd461a755369a4eb14e9f1d4c0c6d35a9b95a976224f2a9538b9c86ed6986554ff2a989d60cb5661732b9482228da4492a156299286a5aa2a92c0887da10aa919849bc55e3231938d0c7064d3f3a31ffb5a45854d8a558530ca2e2754707ebb661b2,0x2e54919f9343b23d26a69d54deb76be228f17b8ccc916d6a265632db979cc1667]) s13_cfg s13_l_7 rfl (by decide+kernel)
def s13_x_8:=toC256 s13_d_8
def s13_d_9:=s13s 1 [0xff]
theorem s13_l_9:LevelN true s13_T 9 s13_d_9:=levelStep_fast (nx:=s13_x_8) (s13h 18 53 [0x555555555555555a755]) s13_cfg s13_l_8 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s13_L:LowN true s13_R s13_T 10:=lowSearch s13_B s13_l_9 (by decide+kernel)

def s14_T:Nat:=0xacacacacacacacac
def s14_R:List Nat:=[0,1,2]
def s14_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5)]
theorem s14_B:baseOK s14_T s14_R s14_E=true:=by decide+kernel
def s14_Z:List SliceD:=[]
theorem s14_Z_ok:∀ s ∈ s14_Z,SliceProp true s14_R s14_T s:=fun _ h=>by cases h
def s14_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s14_t:Tabs:=(s14_C.map (mkCut true s14_Z),[2,3,5,7],[0,1,4,6])
theorem s14_tp:TabsP true s14_R s14_T s14_t:=mkTabsP (cutsGood s14_Z_ok (by decide)) (by decide+kernel)
def s14_PM:List Nat:=[4,8,32,0x80]
def s14_QM:List Nat:=[1,2,16,64]
def s14_C16:=toC16 s14_t.cuts
theorem s14_cfg:DagCfg true s14_R s14_T s14_E s14_t 0 15 16 0x1111 0xffff s14_PM s14_QM s14_C16:=mkDagCfg s14_B s14_tp (by decide+kernel)
def s14_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s14s:=Packed.states g_in3 g_bank 12
def s14h:=Packed.hints s14_code
def s14_d_2:=s14s 1 [63]
theorem s14_l_2:LevelN true s14_T 2 s14_d_2:=levelStep_fast (nx:=[]) (s14h 0 0 [0]) s14_cfg (LevelN_nil true s14_T 1) rfl (by decide+kernel)
theorem s14_L:LowN true s14_R s14_T 3:=lowSearch s14_B s14_l_2 (by decide+kernel)

def s15_T:Nat:=0xef20ef20ef20ef2
def s15_R:List Nat:=[0,1,2,3]
def s15_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10)]
theorem s15_B:baseOK s15_T s15_R s15_E=true:=by decide+kernel
theorem s15_s_0:SliceProp true s15_R s15_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s15_B s0_B s0_L (by decide+kernel)
theorem s15_s_1:SliceProp true s15_R s15_T (0x5555555555555555,4,[1,2,3],false):=mkSlice (w:=0) s15_B s7_B s7_L (by decide+kernel)
theorem s15_s_2:SliceProp true s15_R s15_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s15_B s14_B s14_L (by decide+kernel)
theorem s15_s_3:SliceProp true s15_R s15_T (0x3333333333333333,3,[0,2,3],false):=mkSlice (w:=0) s15_B s2_B s2_L (by decide+kernel)
def s15_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0x5555555555555555,4,[1,2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0x3333333333333333,3,[0,2,3],false)]
theorem s15_Z_ok:∀ s ∈ s15_Z,SliceProp true s15_R s15_T s:=by
 intro s hs;simp only [s15_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s15_s_0
 · exact s15_s_1
 · exact s15_s_2
 · exact s15_s_3
def s15_C:=uC [0x60080080004]
def s15_t:Tabs:=(s15_C.map (mkCut true s15_Z),[1,4,5,6,7,9,10,11],[0,2,3,8,12,13,14,15])
theorem s15_tp:TabsP true s15_R s15_T s15_t:=mkTabsP (cutsGood s15_Z_ok (by decide+kernel)) (by decide+kernel)
def s15_PM:List Nat:=[2,16,32,64,0x80,0x200,0x400,0x800]
def s15_QM:List Nat:=[1,4,8,0x100,0x1000,0x2000,0x4000,0x8000]
def s15_C16:=toC16 s15_t.cuts
theorem s15_cfg:DagCfg true s15_R s15_T s15_E s15_t 4 0xff 0x100 0x101010101010101 0xffffffffffffffff s15_PM s15_QM s15_C16:=mkDagCfg s15_B s15_tp (by decide+kernel)
def s15_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65537,1))
def s15s:=Packed.states g_in4 g_bank 12
def s15h:=Packed.hints s15_code
def s15_d_4:=s15s 3 [0x178723fe9b]
theorem s15_l_4:LevelN true s15_T 4 s15_d_4:=levelStep_fast (nx:=[]) (s15h 0 4 [0]) s15_cfg (LevelN_nil true s15_T 3) rfl (by decide+kernel)
def s15_x_4:=toC256 s15_d_4
def s15_d_5:=s15s 1 [0x7f]
theorem s15_l_5:LevelN true s15_T 5 s15_d_5:=levelStep_fast (nx:=s15_x_4) (s15h 2 4 [1]) s15_cfg s15_l_4 rfl (by decide+kernel)
theorem s15_L:LowN true s15_R s15_T 6:=lowSearch s15_B s15_l_5 (by decide+kernel)

def s16_T:Nat:=0xee20ee20ee20ee2
def s16_R:List Nat:=[0,1,2,3]
def s16_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
theorem s16_B:baseOK s16_T s16_R s16_E=true:=by decide+kernel
theorem s16_s_0:SliceProp true s16_R s16_T (0x8888888888888888,3,[2,3],false):=mkSlice (w:=3) s16_B s0_B s0_L (by decide+kernel)
theorem s16_s_1:SliceProp true s16_R s16_T (0xf0f0f0f0f0f0f0f,3,[3,0,1],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
theorem s16_s_2:SliceProp true s16_R s16_T (0xff00ff00ff00ff,3,[2,0,1],false):=mkSlice (w:=0) s16_B s14_B s14_L (by decide+kernel)
def s16_Z:List SliceD:=[(0x8888888888888888,3,[2,3],false),(0xf0f0f0f0f0f0f0f,3,[3,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false)]
theorem s16_Z_ok:∀ s ∈ s16_Z,SliceProp true s16_R s16_T s:=by
 intro s hs;simp only [s16_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl
 · exact s16_s_0
 · exact s16_s_1
 · exact s16_s_2
def s16_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[]),(2,[])]
def s16_t:Tabs:=(s16_C.map (mkCut true s16_Z),[1,5,6,7,9,10,11],[0,2,3,4,8,12,13,14,15])
theorem s16_tp:TabsP true s16_R s16_T s16_t:=mkTabsP (cutsGood s16_Z_ok (by decide+kernel)) (by decide+kernel)
def s16_PM:List Nat:=[2,32,64,0x80,0x200,0x400,0x800]
def s16_QM:List Nat:=[1,4,8,16,0x100,0x1000,0x2000,0x4000,0x8000]
def s16_C16:=toC16 s16_t.cuts
theorem s16_cfg:DagCfg true s16_R s16_T s16_E s16_t 3 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s16_PM s16_QM s16_C16:=mkDagCfg s16_B s16_tp (by decide+kernel)
def s16_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65537,1) else (65537,1))
def s16s:=Packed.states g_in4 g_bank 12
def s16h:=Packed.hints s16_code
def s16_d_4:=s16s 1 [0x1c9f]
theorem s16_l_4:LevelN true s16_T 4 s16_d_4:=levelStep_fast (nx:=[]) (s16h 0 3 [0]) s16_cfg (LevelN_nil true s16_T 3) rfl (by decide+kernel)
def s16_x_4:=toC256 s16_d_4
def s16_d_5:=s16s 1 [0x7f]
theorem s16_l_5:LevelN true s16_T 5 s16_d_5:=levelStep_fast (nx:=s16_x_4) (s16h 1 3 [0]) s16_cfg s16_l_4 rfl (by decide+kernel)
theorem s16_L:LowN true s16_R s16_T 6:=lowSearch s16_B s16_l_5 (by decide+kernel)

def s17_T:Nat:=0xaaecaaecaaecaaec
def s17_R:List Nat:=[0,1,2,3]
def s17_E:List (Nat×Nat×Nat):=[(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
theorem s17_B:baseOK s17_T s17_R s17_E=true:=by decide+kernel
def s17_Z:List SliceD:=[]
theorem s17_Z_ok:∀ s ∈ s17_Z,SliceProp true s17_R s17_T s:=fun _ h=>by cases h
def s17_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s17_t:Tabs:=(s17_C.map (mkCut true s17_Z),[2,3,5,6,7,9,11,13,15],[0,1,4,8,10,12,14])
theorem s17_tp:TabsP true s17_R s17_T s17_t:=mkTabsP (cutsGood s17_Z_ok (by decide)) (by decide+kernel)
def s17_PM:List Nat:=[4,8,32,64,0x80,0x200,0x800,0x2000,0x8000]
def s17_QM:List Nat:=[1,2,16,0x100,0x400,0x1000,0x4000]
def s17_C16:=toC16 s17_t.cuts
theorem s17_cfg:DagCfg true s17_R s17_T s17_E s17_t 0 0x7f 0x80 0x102040810204081 0x7fffffffffffffff s17_PM s17_QM s17_C16:=mkDagCfg s17_B s17_tp (by decide+kernel)
def s17_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s17s:=Packed.states g_in4 g_bank 12
def s17h:=Packed.hints s17_code
def s17_d_3:=s17s 1 [0x7f]
theorem s17_l_3:LevelN true s17_T 3 s17_d_3:=levelStep_fast (nx:=[]) (s17h 0 0 [0]) s17_cfg (LevelN_nil true s17_T 2) rfl (by decide+kernel)
theorem s17_L:LowN true s17_R s17_T 4:=lowSearch s17_B s17_l_3 (by decide+kernel)

def s18_T:Nat:=0x9898989898989898
def s18_R:List Nat:=[0,1,2]
def s18_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4)]
theorem s18_B:baseOK s18_T s18_R s18_E=true:=by decide+kernel
theorem s18_s_0:SliceProp true s18_R s18_T (0xf0f0f0f0f0f0f0f0,3,[0,1],true):=mkSlice (w:=4) s18_B s0_B s0_L (by decide+kernel)
def s18_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[0,1],true)]
theorem s18_Z_ok:∀ s ∈ s18_Z,SliceProp true s18_R s18_T s:=by
 intro s hs;simp only [s18_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s18_s_0
def s18_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s18_t:Tabs:=(s18_C.map (mkCut true s18_Z),[3,4,7],[0,1,2,5,6])
theorem s18_tp:TabsP true s18_R s18_T s18_t:=mkTabsP (cutsGood s18_Z_ok (by decide+kernel)) (by decide+kernel)
def s18_PM:List Nat:=[8,16,0x80]
def s18_QM:List Nat:=[1,2,4,32,64]
def s18_C16:=toC16 s18_t.cuts
theorem s18_cfg:DagCfg true s18_R s18_T s18_E s18_t 1 31 32 0x421 0x7fff s18_PM s18_QM s18_C16:=mkDagCfg s18_B s18_tp (by decide+kernel)
def s18_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s18s:=Packed.states g_in3 g_bank 12
def s18h:=Packed.hints s18_code
def s18_d_3:=s18s 1 [63]
theorem s18_l_3:LevelN true s18_T 3 s18_d_3:=levelStep_fast (nx:=[]) (s18h 0 1 [0]) s18_cfg (LevelN_nil true s18_T 2) rfl (by decide+kernel)
theorem s18_L:LowN true s18_R s18_T 4:=lowSearch s18_B s18_l_3 (by decide+kernel)

def s19_T:Nat:=0x6a6a6a6a6a6a6a6a
def s19_R:List Nat:=[0,1,2]
def s19_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6)]
theorem s19_B:baseOK s19_T s19_R s19_E=true:=by decide+kernel
theorem s19_s_0:SliceProp true s19_R s19_T (0xcccccccccccccccc,3,[0,2],false):=mkSlice (w:=2) s19_B s0_B s0_L (by decide+kernel)
def s19_Z:List SliceD:=[(0xcccccccccccccccc,3,[0,2],false)]
theorem s19_Z_ok:∀ s ∈ s19_Z,SliceProp true s19_R s19_T s:=by
 intro s hs;simp only [s19_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s19_s_0
def s19_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s19_t:Tabs:=(s19_C.map (mkCut true s19_Z),[1,3,5,6],[0,2,4,7])
theorem s19_tp:TabsP true s19_R s19_T s19_t:=mkTabsP (cutsGood s19_Z_ok (by decide+kernel)) (by decide+kernel)
def s19_PM:List Nat:=[2,8,32,64]
def s19_QM:List Nat:=[1,4,16,0x80]
def s19_C16:=toC16 s19_t.cuts
theorem s19_cfg:DagCfg true s19_R s19_T s19_E s19_t 1 15 16 0x1111 0xffff s19_PM s19_QM s19_C16:=mkDagCfg s19_B s19_tp (by decide+kernel)
def s19_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s19s:=Packed.states g_in3 g_bank 12
def s19h:=Packed.hints s19_code
def s19_d_3:=s19s 1 [63]
theorem s19_l_3:LevelN true s19_T 3 s19_d_3:=levelStep_fast (nx:=[]) (s19h 0 1 [0]) s19_cfg (LevelN_nil true s19_T 2) rfl (by decide+kernel)
theorem s19_L:LowN true s19_R s19_T 4:=lowSearch s19_B s19_l_3 (by decide+kernel)

def s20_T:Nat:=0xee2f2e20ee2f2e2
def s20_R:List Nat:=[0,1,2,3,4]
def s20_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,4,12),(4,10,26)]
theorem s20_B:baseOK s20_T s20_R s20_E=true:=by decide+kernel
theorem s20_s_0:SliceProp true s20_R s20_T (0x4400440044004400,3,[2,4],false):=mkSlice (w:=10) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_1:SliceProp true s20_R s20_T (0x8888000088880000,3,[2,3],false):=mkSlice (w:=19) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_2:SliceProp true s20_R s20_T (0x3300330033003300,3,[0,2,4],false):=mkSlice (w:=8) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_3:SliceProp true s20_R s20_T (0x3030303030303030,3,[0,3,4],false):=mkSlice (w:=4) s20_B s2_B s2_L (by decide+kernel)
theorem s20_s_4:SliceProp true s20_R s20_T (0xf000f000f000f00,3,[4,0,1],false):=mkSlice (w:=8) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_5:SliceProp true s20_R s20_T (0x8800880088008800,3,[2,4],false):=mkSlice (w:=11) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_6:SliceProp true s20_R s20_T (0xffff0000ffff0000,6,[0,1,2,3],false):=mkSlice (w:=16) s20_B s16_B s16_L (by decide+kernel)
theorem s20_s_7:SliceProp true s20_R s20_T (0xf0f00000f0f0000,3,[3,0,1],false):=mkSlice (w:=16) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_8:SliceProp true s20_R s20_T (0xff000000ff,3,[2,0,1],false):=mkSlice (w:=0) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_9:SliceProp true s20_R s20_T (0xff000000ff0000,3,[2,0,1],false):=mkSlice (w:=16) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_10:SliceProp true s20_R s20_T (0xff00ff00ff00ff,3,[2,0,1],false):=mkSlice (w:=0) s20_B s14_B s14_L (by decide+kernel)
theorem s20_s_11:SliceProp true s20_R s20_T (0xff00ff00ff00ff00,6,[0,1,2,4],false):=mkSlice (w:=8) s20_B s15_B s15_L (by decide+kernel)
theorem s20_s_12:SliceProp true s20_R s20_T (0xffff0000ffff,4,[2,0,3,1],false):=mkSlice (w:=0) s20_B s17_B s17_L (by decide+kernel)
theorem s20_s_13:SliceProp true s20_R s20_T (0x5555555555555555,7,[1,2,3,4],false):=mkSlice (w:=0) s20_B s3_B s3_L (by decide+kernel)
theorem s20_s_14:SliceProp true s20_R s20_T (0xaa00aa00aa00aa00,4,[2,4,1],true):=mkSlice (w:=9) s20_B s18_B s18_L (by decide+kernel)
theorem s20_s_15:SliceProp true s20_R s20_T (0x4444000044440000,3,[2,3],false):=mkSlice (w:=18) s20_B s0_B s0_L (by decide+kernel)
theorem s20_s_16:SliceProp true s20_R s20_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s20_B s19_B s19_L (by decide+kernel)
theorem s20_s_17:SliceProp true s20_R s20_T (0x5050505050505050,3,[1,3,4],false):=mkSlice (w:=4) s20_B s2_B s2_L (by decide+kernel)
def s20_Z:List SliceD:=[(0x4400440044004400,3,[2,4],false),(0x8888000088880000,3,[2,3],false),(0x3300330033003300,3,[0,2,4],false),(0x3030303030303030,3,[0,3,4],false),(0xf000f000f000f00,3,[4,0,1],false),(0x8800880088008800,3,[2,4],false),(0xffff0000ffff0000,6,[0,1,2,3],false),(0xf0f00000f0f0000,3,[3,0,1],false),(0xff000000ff,3,[2,0,1],false),(0xff000000ff0000,3,[2,0,1],false),(0xff00ff00ff00ff,3,[2,0,1],false),(0xff00ff00ff00ff00,6,[0,1,2,4],false),(0xffff0000ffff,4,[2,0,3,1],false),(0x5555555555555555,7,[1,2,3,4],false),(0xaa00aa00aa00aa00,4,[2,4,1],true),(0x4444000044440000,3,[2,3],false),(0x8888888888888888,4,[2,3,4],false),(0x5050505050505050,3,[1,3,4],false)]
theorem s20_Z_ok:∀ s ∈ s20_Z,SliceProp true s20_R s20_T s:=by
 intro s hs;simp only [s20_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s20_s_0
 · exact s20_s_1
 · exact s20_s_2
 · exact s20_s_3
 · exact s20_s_4
 · exact s20_s_5
 · exact s20_s_6
 · exact s20_s_7
 · exact s20_s_8
 · exact s20_s_9
 · exact s20_s_10
 · exact s20_s_11
 · exact s20_s_12
 · exact s20_s_13
 · exact s20_s_14
 · exact s20_s_15
 · exact s20_s_16
 · exact s20_s_17
def s20_C:=uC [0x18820210461a22630883464c411068898c3a0d19310741a320208834620611068c40c3a0d09218841a120310834088488c420d18a21a1263108346248308310b02031642c068c210d18921620e43461c8688210d01e3102088342008680e01310441a1044346208680c0160280480800e01802804006008008002c,0x18811318461a50c310208c34a14620411868c40898c3b0d04]
def s20_t:Tabs:=(s20_C.map (mkCut true s20_Z),[1,5,6,7,9,12,13,14,15,17,21,22,23,25,26,27],[0,2,3,4,8,10,11,16,18,19,20,24,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s20_tp:TabsP true s20_R s20_T s20_t:=mkTabsP (cutsGood s20_Z_ok (by decide+kernel)) (by decide+kernel)
def s20_PM:List Nat:=[2,32,64,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x200000,0x400000,0x800000,0x2000000,0x4000000,0x8000000]
def s20_QM:List Nat:=[1,4,8,16,0x100,0x400,0x800,0x10000,0x40000,0x80000,0x100000,0x1000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s20_C16:=toC16 s20_t.cuts
set_option maxHeartbeats 0 in
theorem s20_cfg:DagCfg true s20_R s20_T s20_E s20_t 48 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16:=mkDagCfg s20_B s20_tp (by decide+kernel)
def s20_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (65539,7) else (51,7)) else (63,6)) else (bif bt v 5 then (15,6) else (14,6))) else (bif bt v 4 then (bif bt v 5 then (12,6) else (11,6)) else (bif bt v 5 then (9,6) else (3,6)))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (2,6) else (1,6)) else (10,5)) else (bif bt v 4 then (8,5) else (7,5)))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (6,5) else (5,5)) else (4,4)) else (65544,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65542,2)))
def s20s:=Packed.states g_in5 g_bank 12
def s20h:=Packed.hints s20_code
def s20_d_2:=s20s 1 [0x4e1941a33e]
theorem s20_l_2:LevelN true s20_T 2 s20_d_2:=levelStep_fast (nx:=[]) (s20h 0 48 [0]) s20_cfg (LevelN_nil true s20_T 1) rfl (by decide+kernel)
def s20_x_2:=toC256 s20_d_2
def s20_d_3:=s20s 6 [0x4e121c57aa458068c10a7d024e13122bb94982301bafa4e]
theorem s20_l_3:LevelN true s20_T 3 s20_d_3:=levelStep_fast (nx:=s20_x_2) (s20h 2 48 [0x3fa]) s20_cfg s20_l_2 rfl (by decide+kernel)
def s20_x_3:=toC256 s20_d_3
def s20_d_4:=s20s 30 [0xaf434685dc045df9f0601a30429f07270a0f6061f0939f848d654b70a682bc24ec24576c30eb051c21f050e868d83bb042b02bd66423ec272a8d0d1b8e0e284612810a9c49f043d1ba94d6012769211b22bb172fc10929d08dd558846128fc48dd7d2046e4e379]
theorem s20_l_4:LevelN true s20_T 4 s20_d_4:=levelStep_fast (nx:=s20_x_3) (s20h 18 48 [0x1cfc322cab38f3f0c9f91c1871]) s20_cfg s20_l_3 rfl (by decide+kernel)
def s20_x_4:=toC256 s20_d_4
abbrev s20L5:=LevelN true s20_T 5
theorem s20g5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s20_T 4 48 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_x_4 Wp hs=true):s20L5 Wp:=levelStep_fast (nx:=s20_x_4) hs s20_cfg s20_l_4 rfl h
def s20d5_0:=s20s 48 [0x78042b162ad27845f15d87ef8efcec3d30c364f08be61d0fc230007c3af04761014a87daf48e412ac0d1b1c30776ae84042b321a35eba042af212b33a11f4f420a459d272af5e0a449cedc8dc53d7cd08c1ad3e1a0eee5238c06ea9ebc60127572598fb21182916e6f31fc58303f2c11bca63c944e3f47f9]
set_option maxHeartbeats 0 in
theorem s20l5_0:s20L5 s20d5_0:=s20g5 (s20h 52 48 [0x1401bb7e690110090d00c34afb61cf9721cf917d0644b25d18b3651af4fef57965c8b12432]) (by decide+kernel)
def s20d5_1:=s20s 27 [0x38094a9e10f8a8d868d077608540415ea02ba1a34043d3e11f427291e1a363e3b8504042b1ee1829cf8a3b30fa72118b30f9f2c024ec7ba1acb052dd0460a682bc24e9c83d45f0d1b1c04f07cf]
set_option maxHeartbeats 0 in
theorem s20l5_1:s20L5 s20d5_1:=s20g5 (s20h 72 70 [0x156b2d7861b30c6b32d7ba01fdce9d871e3f2d5576b3c7e5621e4c9bfddaa720d6794f0195fdb4e840702d2ad5ab4ab0cad53de3]) (by decide+kernel)
def s20_d_5:=(s20d5_0++s20d5_1)
theorem s20_l_5:s20L5 s20_d_5:=(LA s20l5_0 s20l5_1)
def s20_x_5:=toC256 s20_d_5
abbrev s20L6:=LevelN true s20_T 6
theorem s20g6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true s20_T 5 48 0xffff 0x10000 (ofL [0x1000100010001,0x10001000100010,0x100010001000100,0x100010001000,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xffff]) s20_PM s20_QM s20_C16 s20_x_5 Wp hs=true):s20L6 Wp:=levelStep_fast (nx:=s20_x_5) hs s20_cfg s20_l_5 rfl h
def s20d6_0:=s20s 48 [0xab41efc7ec272bc2ba7e13b1e9647be110522bfbc8fdd82fc37a5db4237f484d9061b06193f689d3e97bf07e60bcb23df08bfbc8c16e8802ed78a1786014a06b63f01e976d5a009e9647ba112b20a452f2304109a07e57afe7d2f511e65007d]
set_option maxHeartbeats 0 in
theorem s20l6_0:s20L6 s20d6_0:=s20g6 (s20h 111 48 [0x43b518d964d04482e5a6966fb48767ba480f204a11de8d482ed203c8134d311453bb2769ed9654cb4d1f67b91aa9a9e7bc334322e7e44930f2ebc9f24425fec77224be8c4f1df9efd12472802783cf]) (by decide+kernel)
def s20d6_1:=s20s 42 [0x12a81a347083bb40429040aea7dc081a3469c0446810a7f09593e11f04df1f842148d64f939438291273a0dc4025405ec7ef3c230579f0c0eec7ec2f2bdc60f6e30093afda1acb05db40af60bd5e4805f8fc220a441ea9f5e38f42784f]
set_option maxHeartbeats 0 in
theorem s20l6_1:s20L6 s20d6_1:=s20g6 (s20h 200 94 [0x2622c8a87cb2dbaef40b5854375897149d54d5addb54d1912a89c51cee1586d3d6166a0522cf1501a7649d0ec13ca150a1a6d8fbcd158a9671c564eab05a0f7851f7942e275dd1ea5920a0603cb9b3e58d3ad8ac531c903b42b1618b09c7baed628f8e79318eaf436ca3deaf586ebb6deb01eb867bd5a9aa74ad9addb3695aea,0xb80ae291f2f19b8e76e642cbae0a8ee31719d4b70c44e5d6dd7b3]) (by decide+kernel)
def s20_d_6:=(s20d6_0++s20d6_1)
theorem s20_l_6:s20L6 s20_d_6:=(LA s20l6_0 s20l6_1)
def s20_x_6:=toC256 s20_d_6
def s20_d_7:=s20s 16 [0x583be10560291178300d803d478138061e822000fe53d]
theorem s20_l_7:LevelN true s20_T 7 s20_d_7:=levelStep_fast (nx:=s20_x_6) (s20h 168 48 [0x17900d44d17ef4b84a5172a87676240da71217fc4903a70284dd28d8e043174f0f390c6fa790f08f92a328831ee46e9526802cc5ba3d177c7c5e5f1f1d45d54b974901ee04659748e6b900c0645012538a688bc266b8887c901333b8d9084fa48891cb713efd00796d1783e79ea5d1eb8c04aa7c8db44f5d96889249258]) s20_cfg s20_l_6 rfl (by decide+kernel)
def s20_x_7:=toC256 s20_d_7
def s20_d_8:=s20s 1 [0xff]
theorem s20_l_8:LevelN true s20_T 8 s20_d_8:=levelStep_fast (nx:=s20_x_7) (s20h 11 48 [0x249e95c9258]) s20_cfg s20_l_7 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s20_L:LowN true s20_R s20_T 9:=lowSearch s20_B s20_l_8 (by decide+kernel)

def s21_T:Nat:=0x98f098f098f098f0
def s21_R:List Nat:=[0,1,2,3]
def s21_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s21_B:baseOK s21_T s21_R s21_E=true:=by decide+kernel
theorem s21_s_0:SliceProp true s21_R s21_T (0xff00ff00ff00ff00,4,[0,1,2],false):=mkSlice (w:=8) s21_B s18_B s18_L (by decide+kernel)
theorem s21_s_1:SliceProp true s21_R s21_T (0xf0f0f0f0f0f0f0f0,4,[3,0,1],true):=mkSlice (w:=4) s21_B s1_B s1_L (by decide+kernel)
theorem s21_s_2:SliceProp true s21_R s21_T (0xcccccccccccccccc,3,[0,2,3],false):=mkSlice (w:=2) s21_B s14_B s14_L (by decide+kernel)
theorem s21_s_3:SliceProp true s21_R s21_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s21_B s14_B s14_L (by decide+kernel)
def s21_Z:List SliceD:=[(0xff00ff00ff00ff00,4,[0,1,2],false),(0xf0f0f0f0f0f0f0f0,4,[3,0,1],true),(0xcccccccccccccccc,3,[0,2,3],false),(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s21_Z_ok:∀ s ∈ s21_Z,SliceProp true s21_R s21_T s:=by
 intro s hs;simp only [s21_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl
 · exact s21_s_0
 · exact s21_s_1
 · exact s21_s_2
 · exact s21_s_3
def s21_C:=uC [0x60080080004]
def s21_t:Tabs:=(s21_C.map (mkCut true s21_Z),[4,5,6,7,11,12,15],[0,1,2,3,8,9,10,13,14])
theorem s21_tp:TabsP true s21_R s21_T s21_t:=mkTabsP (cutsGood s21_Z_ok (by decide+kernel)) (by decide+kernel)
def s21_PM:List Nat:=[16,32,64,0x80,0x800,0x1000,0x8000]
def s21_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x2000,0x4000]
def s21_C16:=toC16 s21_t.cuts
theorem s21_cfg:DagCfg true s21_R s21_T s21_E s21_t 4 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s21_PM s21_QM s21_C16:=mkDagCfg s21_B s21_tp (by decide+kernel)
def s21_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65537,1) else (65537,1))
def s21s:=Packed.states g_in4 g_bank 12
def s21h:=Packed.hints s21_code
def s21_d_4:=s21s 1 [0xb9f]
theorem s21_l_4:LevelN true s21_T 4 s21_d_4:=levelStep_fast (nx:=[]) (s21h 0 4 [0]) s21_cfg (LevelN_nil true s21_T 3) rfl (by decide+kernel)
def s21_x_4:=toC256 s21_d_4
def s21_d_5:=s21s 1 [0x7f]
theorem s21_l_5:LevelN true s21_T 5 s21_d_5:=levelStep_fast (nx:=s21_x_4) (s21h 1 4 [0]) s21_cfg s21_l_4 rfl (by decide+kernel)
theorem s21_L:LowN true s21_R s21_T 6:=lowSearch s21_B s21_l_5 (by decide+kernel)

def s22_T:Nat:=0x880088008800880
def s22_R:List Nat:=[0,1,2,3]
def s22_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,3,11)]
theorem s22_B:baseOK s22_T s22_R s22_E=true:=by decide+kernel
theorem s22_s_0:SliceProp true s22_R s22_T (0xcccccccccccccccc,4,[0,2,3],false):=mkSlice (w:=2) s22_B s1_B s1_L (by decide+kernel)
def s22_Z:List SliceD:=[(0xcccccccccccccccc,4,[0,2,3],false)]
theorem s22_Z_ok:∀ s ∈ s22_Z,SliceProp true s22_R s22_T s:=by
 intro s hs;simp only [s22_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s22_s_0
def s22_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s22_t:Tabs:=(s22_C.map (mkCut true s22_Z),[7,11],[0,1,2,3,4,5,6,8,9,10,12,13,14,15])
theorem s22_tp:TabsP true s22_R s22_T s22_t:=mkTabsP (cutsGood s22_Z_ok (by decide+kernel)) (by decide+kernel)
def s22_PM:List Nat:=[0x80,0x800]
def s22_QM:List Nat:=[1,2,4,8,16,32,64,0x100,0x200,0x400,0x1000,0x2000,0x4000,0x8000]
def s22_C16:=toC16 s22_t.cuts
theorem s22_cfg:DagCfg true s22_R s22_T s22_E s22_t 1 0x3fff 0x4000 0x4001 0xfffffff s22_PM s22_QM s22_C16:=mkDagCfg s22_B s22_tp (by decide+kernel)
def s22_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s22s:=Packed.states g_in4 g_bank 12
def s22h:=Packed.hints s22_code
def s22_d_4:=s22s 1 [0x7f]
theorem s22_l_4:LevelN true s22_T 4 s22_d_4:=levelStep_fast (nx:=[]) (s22h 0 1 [0]) s22_cfg (LevelN_nil true s22_T 3) rfl (by decide+kernel)
theorem s22_L:LowN true s22_R s22_T 5:=lowSearch s22_B s22_l_4 (by decide+kernel)

def s23_T:Nat:=0x2ca02ca02ca02ca
def s23_R:List Nat:=[0,1,2,3]
def s23_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,1,5),(3,3,11)]
theorem s23_B:baseOK s23_T s23_R s23_E=true:=by decide+kernel
theorem s23_s_0:SliceProp true s23_R s23_T (0xaaaaaaaaaaaaaaaa,3,[3,2,1],true):=mkSlice (w:=1) s23_B s14_B s14_L (by decide+kernel)
theorem s23_s_1:SliceProp true s23_R s23_T (0xff00ff00ff00ff,3,[1,0,2],false):=mkSlice (w:=0) s23_B s14_B s14_L (by decide+kernel)
def s23_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[3,2,1],true),(0xff00ff00ff00ff,3,[1,0,2],false)]
theorem s23_Z_ok:∀ s ∈ s23_Z,SliceProp true s23_R s23_T s:=by
 intro s hs;simp only [s23_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl
 · exact s23_s_0
 · exact s23_s_1
def s23_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[]),(1,[])]
def s23_t:Tabs:=(s23_C.map (mkCut true s23_Z),[1,3,6,7,9],[0,2,4,5,8,10,11,12,13,14,15])
theorem s23_tp:TabsP true s23_R s23_T s23_t:=mkTabsP (cutsGood s23_Z_ok (by decide+kernel)) (by decide+kernel)
def s23_PM:List Nat:=[2,8,64,0x80,0x200]
def s23_QM:List Nat:=[1,4,16,32,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s23_C16:=toC16 s23_t.cuts
theorem s23_cfg:DagCfg true s23_R s23_T s23_E s23_t 2 0x7ff 0x800 0x100200400801 0x7fffffffffffff s23_PM s23_QM s23_C16:=mkDagCfg s23_B s23_tp (by decide+kernel)
def s23_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65544,1) else (65544,1))
def s23s:=Packed.states g_in4 g_bank 12
def s23h:=Packed.hints s23_code
def s23_d_3:=s23s 2 [0x261f41d]
theorem s23_l_3:LevelN true s23_T 3 s23_d_3:=levelStep_fast (nx:=[]) (s23h 0 2 [0]) s23_cfg (LevelN_nil true s23_T 2) rfl (by decide+kernel)
def s23_x_3:=toC256 s23_d_3
def s23_d_4:=s23s 1 [0x7f]
theorem s23_l_4:LevelN true s23_T 4 s23_d_4:=levelStep_fast (nx:=s23_x_3) (s23h 1 2 [0]) s23_cfg s23_l_3 rfl (by decide+kernel)
theorem s23_L:LowN true s23_R s23_T 5:=lowSearch s23_B s23_l_4 (by decide+kernel)

def s24_T:Nat:=0x88f088f088f088f0
def s24_R:List Nat:=[0,1,2,3]
def s24_E:List (Nat×Nat×Nat):=[(0,10,11),(1,9,11),(2,0,4),(3,3,11)]
theorem s24_B:baseOK s24_T s24_R s24_E=true:=by decide+kernel
theorem s24_s_0:SliceProp true s24_R s24_T (0xaaaaaaaaaaaaaaaa,3,[1,2,3],false):=mkSlice (w:=1) s24_B s14_B s14_L (by decide+kernel)
def s24_Z:List SliceD:=[(0xaaaaaaaaaaaaaaaa,3,[1,2,3],false)]
theorem s24_Z_ok:∀ s ∈ s24_Z,SliceProp true s24_R s24_T s:=by
 intro s hs;simp only [s24_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s24_s_0
def s24_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s24_t:Tabs:=(s24_C.map (mkCut true s24_Z),[4,5,6,7,11,15],[0,1,2,3,8,9,10,12,13,14])
theorem s24_tp:TabsP true s24_R s24_T s24_t:=mkTabsP (cutsGood s24_Z_ok (by decide+kernel)) (by decide+kernel)
def s24_PM:List Nat:=[16,32,64,0x80,0x800,0x8000]
def s24_QM:List Nat:=[1,2,4,8,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s24_C16:=toC16 s24_t.cuts
theorem s24_cfg:DagCfg true s24_R s24_T s24_E s24_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s24_PM s24_QM s24_C16:=mkDagCfg s24_B s24_tp (by decide+kernel)
def s24_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s24s:=Packed.states g_in4 g_bank 12
def s24h:=Packed.hints s24_code
def s24_d_3:=s24s 1 [0x7f]
theorem s24_l_3:LevelN true s24_T 3 s24_d_3:=levelStep_fast (nx:=[]) (s24h 0 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl (by decide+kernel)
theorem s24_L:LowN true s24_R s24_T 4:=lowSearch s24_B s24_l_3 (by decide+kernel)

def s25_T:Nat:=0x2caca0a02caca0a
def s25_R:List Nat:=[0,1,2,3,4]
def s25_E:List (Nat×Nat×Nat):=[(0,0,1),(1,12,14),(2,1,5),(3,6,14),(4,6,22)]
theorem s25_B:baseOK s25_T s25_R s25_E=true:=by decide+kernel
theorem s25_s_0:SliceProp true s25_R s25_T (0xa0a0a0a0a0a0a0a0,4,[1,3,4],false):=mkSlice (w:=5) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_1:SliceProp true s25_R s25_T (0xcc00cc00cc00cc,3,[4,0,2],false):=mkSlice (w:=2) s25_B s14_B s14_L (by decide+kernel)
theorem s25_s_2:SliceProp true s25_R s25_T (0xf0f0f0f0f0f0f0f0,4,[1,3,4],false):=mkSlice (w:=4) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_3:SliceProp true s25_R s25_T (0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true):=mkSlice (w:=1) s25_B s21_B s21_L (by decide+kernel)
theorem s25_s_4:SliceProp true s25_R s25_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s25_B s1_B s1_L (by decide+kernel)
theorem s25_s_5:SliceProp true s25_R s25_T (0xcccccccccccccccc,6,[0,2,3,4],false):=mkSlice (w:=2) s25_B s16_B s16_L (by decide+kernel)
theorem s25_s_6:SliceProp true s25_R s25_T (0xff00ff00ff00ff00,5,[0,1,2,4],false):=mkSlice (w:=8) s25_B s23_B s23_L (by decide+kernel)
theorem s25_s_7:SliceProp true s25_R s25_T (0xffff0000ffff0000,5,[0,1,2,3],false):=mkSlice (w:=16) s25_B s23_B s23_L (by decide+kernel)
theorem s25_s_8:SliceProp true s25_R s25_T (0xcccc0000cccc,3,[3,0,2],false):=mkSlice (w:=2) s25_B s14_B s14_L (by decide+kernel)
theorem s25_s_9:SliceProp true s25_R s25_T (0xffff0000ffff,4,[1,3,0,2],false):=mkSlice (w:=0) s25_B s24_B s24_L (by decide+kernel)
theorem s25_s_10:SliceProp true s25_R s25_T (0x5555555555555555,5,[1,2,3,4],false):=mkSlice (w:=0) s25_B s22_B s22_L (by decide+kernel)
def s25_Z:List SliceD:=[(0xa0a0a0a0a0a0a0a0,4,[1,3,4],false),(0xcc00cc00cc00cc,3,[4,0,2],false),(0xf0f0f0f0f0f0f0f0,4,[1,3,4],false),(0xaaaaaaaaaaaaaaaa,6,[3,4,2,1],true),(0x4444444444444444,4,[2,3,4],false),(0xcccccccccccccccc,6,[0,2,3,4],false),(0xff00ff00ff00ff00,5,[0,1,2,4],false),(0xffff0000ffff0000,5,[0,1,2,3],false),(0xcccc0000cccc,3,[3,0,2],false),(0xffff0000ffff,4,[1,3,0,2],false),(0x5555555555555555,5,[1,2,3,4],false)]
theorem s25_Z_ok:∀ s ∈ s25_Z,SliceProp true s25_R s25_T s:=by
 intro s hs;simp only [s25_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s25_s_0
 · exact s25_s_1
 · exact s25_s_2
 · exact s25_s_3
 · exact s25_s_4
 · exact s25_s_5
 · exact s25_s_6
 · exact s25_s_7
 · exact s25_s_8
 · exact s25_s_9
 · exact s25_s_10
def s25_C:=uC [0x4088388110601410040c0480800e01802804006008008000e]
def s25_t:Tabs:=(s25_C.map (mkCut true s25_Z),[1,3,9,11,14,15,17,19,22,23,25],[0,2,4,5,6,7,8,10,12,13,16,18,20,21,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s25_tp:TabsP true s25_R s25_T s25_t:=mkTabsP (cutsGood s25_Z_ok (by decide+kernel)) (by decide+kernel)
def s25_PM:List Nat:=[2,8,0x200,0x800,0x4000,0x8000,0x20000,0x80000,0x400000,0x800000,0x2000000]
def s25_QM:List Nat:=[1,4,16,32,64,0x80,0x100,0x400,0x1000,0x2000,0x10000,0x40000,0x100000,0x200000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s25_C16:=toC16 s25_t.cuts
set_option maxHeartbeats 0 in
theorem s25_cfg:DagCfg true s25_R s25_T s25_E s25_t 14 0x1fffff 0x200000 (ofL [0x40000200001,0x200001000008,0x1000008000040,0x40000200]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s25_PM s25_QM s25_C16:=mkDagCfg s25_B s25_tp (by decide+kernel)
def s25_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (14,4) else (12,4)) else (65541,3)) else (bif bt v 2 then (11,3) else (9,3))) else (bif bt v 1 then (bif bt v 2 then (7,3) else (6,3)) else (65537,2)))
def s25s:=Packed.states g_in5 g_bank 12
def s25h:=Packed.hints s25_code
def s25_d_4:=s25s 1 [0xa01a375]
theorem s25_l_4:LevelN true s25_T 4 s25_d_4:=levelStep_fast (nx:=[]) (s25h 0 14 [0]) s25_cfg (LevelN_nil true s25_T 3) rfl (by decide+kernel)
def s25_x_4:=toC256 s25_d_4
def s25_d_5:=s25s 2 [0xd18fc2507d]
theorem s25_l_5:LevelN true s25_T 5 s25_d_5:=levelStep_fast (nx:=s25_x_4) (s25h 4 14 [0x1f5c]) s25_cfg s25_l_4 rfl (by decide+kernel)
def s25_x_5:=toC256 s25_d_5
def s25_d_6:=s25s 4 [0x402910c0fe83d]
theorem s25_l_6:LevelN true s25_T 6 s25_d_6:=levelStep_fast (nx:=s25_x_5) (s25h 19 14 [0x18a3d1e4ce94757164b]) s25_cfg s25_l_5 rfl (by decide+kernel)
def s25_x_6:=toC256 s25_d_6
def s25_d_7:=s25s 1 [0xff]
theorem s25_l_7:LevelN true s25_T 7 s25_d_7:=levelStep_fast (nx:=s25_x_6) (s25h 7 14 [0x6112c]) s25_cfg s25_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s25_L:LowN true s25_R s25_T 8:=lowSearch s25_B s25_l_7 (by decide+kernel)

def s26_T:Nat:=0xef2e2000ef2e2
def s26_R:List Nat:=[0,1,2,3,4]
def s26_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,2,6),(3,4,12),(4,2,18)]
theorem s26_B:baseOK s26_T s26_R s26_E=true:=by decide+kernel
theorem s26_s_0:SliceProp true s26_R s26_T (0x88008800880088,3,[2,4],false):=mkSlice (w:=3) s26_B s0_B s0_L (by decide+kernel)
theorem s26_s_1:SliceProp true s26_R s26_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s26_B s4_B s4_L (by decide+kernel)
theorem s26_s_2:SliceProp true s26_R s26_T (0xf0f0f0f0f0f0f0f,5,[0,4,1,3],false):=mkSlice (w:=0) s26_B s23_B s23_L (by decide+kernel)
theorem s26_s_3:SliceProp true s26_R s26_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s26_B s9_B s9_L (by decide+kernel)
theorem s26_s_4:SliceProp true s26_R s26_T (0xffff0000ffff,4,[2,0,3,1],false):=mkSlice (w:=0) s26_B s17_B s17_L (by decide+kernel)
theorem s26_s_5:SliceProp true s26_R s26_T (0xff000000ff,3,[2,0,1],false):=mkSlice (w:=0) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_6:SliceProp true s26_R s26_T (0xff00ff00ff00ff,6,[0,1,2,4],false):=mkSlice (w:=0) s26_B s16_B s16_L (by decide+kernel)
theorem s26_s_7:SliceProp true s26_R s26_T (0xa0a0a0a0a0a0a0a,3,[3,1,4],true):=mkSlice (w:=1) s26_B s14_B s14_L (by decide+kernel)
theorem s26_s_8:SliceProp true s26_R s26_T (0x44004400440044,3,[2,4],false):=mkSlice (w:=2) s26_B s0_B s0_L (by decide+kernel)
def s26_Z:List SliceD:=[(0x88008800880088,3,[2,4],false),(0x4444444444444444,4,[2,3,4],false),(0xf0f0f0f0f0f0f0f,5,[0,4,1,3],false),(0x5555555555555555,6,[1,2,3,4],false),(0xffff0000ffff,4,[2,0,3,1],false),(0xff000000ff,3,[2,0,1],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0xa0a0a0a0a0a0a0a,3,[3,1,4],true),(0x44004400440044,3,[2,4],false)]
theorem s26_Z_ok:∀ s ∈ s26_Z,SliceProp true s26_R s26_T s:=by
 intro s hs;simp only [s26_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
 · exact s26_s_0
 · exact s26_s_1
 · exact s26_s_2
 · exact s26_s_3
 · exact s26_s_4
 · exact s26_s_5
 · exact s26_s_6
 · exact s26_s_7
 · exact s26_s_8
def s26_C:=uC [0x2044084486150180801018540601c61c818c290300c31241802804006008008000f]
def s26_t:Tabs:=(s26_C.map (mkCut true s26_Z),[1,5,6,7,9,12,13,14,15,17,18,19],[0,2,3,4,8,10,11,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s26_tp:TabsP true s26_R s26_T s26_t:=mkTabsP (cutsGood s26_Z_ok (by decide+kernel)) (by decide+kernel)
def s26_PM:List Nat:=[2,32,64,0x80,0x200,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def s26_QM:List Nat:=[1,4,8,16,0x100,0x400,0x800,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s26_C16:=toC16 s26_t.cuts
set_option maxHeartbeats 0 in
theorem s26_cfg:DagCfg true s26_R s26_T s26_E s26_t 15 0xfffff 0x100000 (ofL [0x10000100001,0x10000100001,0x10000100001,0x10000100001]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff]) s26_PM s26_QM s26_C16:=mkDagCfg s26_B s26_tp (by decide+kernel)
def s26_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (20,4) else (18,4)) else (bif bt v 3 then (16,4) else (15,4))) else (bif bt v 2 then (bif bt v 3 then (11,4) else (4,4)) else (65542,3))) else (bif bt v 1 then (bif bt v 2 then (65541,3) else (65537,3)) else (65544,2)))
def s26s:=Packed.states g_in5 g_bank 12
def s26h:=Packed.hints s26_code
def s26_d_3:=s26s 1 [0x3aa7c769]
theorem s26_l_3:LevelN true s26_T 3 s26_d_3:=levelStep_fast (nx:=[]) (s26h 0 15 [0]) s26_cfg (LevelN_nil true s26_T 2) rfl (by decide+kernel)
def s26_x_3:=toC256 s26_d_3
def s26_d_4:=s26s 10 [0x18845e1d5f4ab5e58bc9beb917ba5a1d564d490b6520f8ec907c94197ca79]
theorem s26_l_4:LevelN true s26_T 4 s26_d_4:=levelStep_fast (nx:=s26_x_3) (s26h 3 15 [0x1ad]) s26_cfg s26_l_3 rfl (by decide+kernel)
def s26_x_4:=toC256 s26_d_4
def s26_d_5:=s26s 15 [0x137cfdcb82f75783c4fda0eab25790b408547fe992ecf92065e3fac9717ac8a57a79]
theorem s26_l_5:LevelN true s26_T 5 s26_d_5:=levelStep_fast (nx:=s26_x_4) (s26h 20 15 [0x45ab7e864d79d5a32d5806]) s26_cfg s26_l_4 rfl (by decide+kernel)
def s26_x_5:=toC256 s26_d_5
def s26_d_6:=s26s 6 [0x561703200f51e8fe53d]
theorem s26_l_6:LevelN true s26_T 6 s26_d_6:=levelStep_fast (nx:=s26_x_5) (s26h 28 15 [0xa17305285498250fa226326b3d2a54628d8]) s26_cfg s26_l_5 rfl (by decide+kernel)
def s26_x_6:=toC256 s26_d_6
def s26_d_7:=s26s 1 [0xff]
theorem s26_l_7:LevelN true s26_T 7 s26_d_7:=levelStep_fast (nx:=s26_x_6) (s26h 4 15 [0x5e0]) s26_cfg s26_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s26_L:LowN true s26_R s26_T 8:=lowSearch s26_B s26_l_7 (by decide+kernel)

def s27_T:Nat:=0x2ee02ee02ee02ee
def s27_R:List Nat:=[0,1,2,3]
def s27_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
theorem s27_B:baseOK s27_T s27_R s27_E=true:=by decide+kernel
def s27_Z:List SliceD:=[]
theorem s27_Z_ok:∀ s ∈ s27_Z,SliceProp true s27_R s27_T s:=fun _ h=>by cases h
def s27_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s27_t:Tabs:=(s27_C.map (mkCut true s27_Z),[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
theorem s27_tp:TabsP true s27_R s27_T s27_t:=mkTabsP (cutsGood s27_Z_ok (by decide)) (by decide+kernel)
def s27_PM:List Nat:=[2,4,8,32,64,0x80,0x200]
def s27_QM:List Nat:=[1,16,0x100,0x400,0x800,0x1000,0x2000,0x4000,0x8000]
def s27_C16:=toC16 s27_t.cuts
theorem s27_cfg:DagCfg true s27_R s27_T s27_E s27_t 0 0x1ff 0x200 0x40201008040201 0x7fffffffffffffff s27_PM s27_QM s27_C16:=mkDagCfg s27_B s27_tp (by decide+kernel)
def s27_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s27s:=Packed.states g_in4 g_bank 12
def s27h:=Packed.hints s27_code
def s27_d_3:=s27s 1 [0x7f]
theorem s27_l_3:LevelN true s27_T 3 s27_d_3:=levelStep_fast (nx:=[]) (s27h 0 0 [0]) s27_cfg (LevelN_nil true s27_T 2) rfl (by decide+kernel)
theorem s27_L:LowN true s27_R s27_T 4:=lowSearch s27_B s27_l_3 (by decide+kernel)

def s28_T:Nat:=0xefef2000efef2
def s28_R:List Nat:=[0,1,2,3,4]
def s28_E:List (Nat×Nat×Nat):=[(0,0,1),(1,1,3),(2,0,4),(3,2,10),(4,2,18)]
theorem s28_B:baseOK s28_T s28_R s28_E=true:=by decide+kernel
theorem s28_s_0:SliceProp true s28_R s28_T (0x808080808080808,3,[3,4],false):=mkSlice (w:=3) s28_B s0_B s0_L (by decide+kernel)
theorem s28_s_1:SliceProp true s28_R s28_T (0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false):=mkSlice (w:=0) s28_B s16_B s16_L (by decide+kernel)
theorem s28_s_2:SliceProp true s28_R s28_T (0x8888888888888888,4,[2,3,4],false):=mkSlice (w:=3) s28_B s5_B s5_L (by decide+kernel)
theorem s28_s_3:SliceProp true s28_R s28_T (0x5555555555555555,6,[1,2,3,4],false):=mkSlice (w:=0) s28_B s8_B s8_L (by decide+kernel)
theorem s28_s_4:SliceProp true s28_R s28_T (0x33003300330033,3,[0,2,4],false):=mkSlice (w:=0) s28_B s2_B s2_L (by decide+kernel)
theorem s28_s_5:SliceProp true s28_R s28_T (0x3333333333333333,4,[0,2,3,4],false):=mkSlice (w:=0) s28_B s27_B s27_L (by decide+kernel)
theorem s28_s_6:SliceProp true s28_R s28_T (0xff00ff00ff00ff,6,[0,1,2,4],false):=mkSlice (w:=0) s28_B s15_B s15_L (by decide+kernel)
theorem s28_s_7:SliceProp true s28_R s28_T (0x4444444444444444,4,[2,3,4],false):=mkSlice (w:=2) s28_B s5_B s5_L (by decide+kernel)
theorem s28_s_8:SliceProp true s28_R s28_T (0xf0f00000f0f,3,[3,0,1],false):=mkSlice (w:=0) s28_B s14_B s14_L (by decide+kernel)
theorem s28_s_9:SliceProp true s28_R s28_T (0xaa00aa00aa00aa,4,[2,4,1],true):=mkSlice (w:=1) s28_B s18_B s18_L (by decide+kernel)
def s28_Z:List SliceD:=[(0x808080808080808,3,[3,4],false),(0xf0f0f0f0f0f0f0f,6,[0,1,3,4],false),(0x8888888888888888,4,[2,3,4],false),(0x5555555555555555,6,[1,2,3,4],false),(0x33003300330033,3,[0,2,4],false),(0x3333333333333333,4,[0,2,3,4],false),(0xff00ff00ff00ff,6,[0,1,2,4],false),(0x4444444444444444,4,[2,3,4],false),(0xf0f00000f0f,3,[3,0,1],false),(0xaa00aa00aa00aa,4,[2,4,1],true)]
theorem s28_Z_ok:∀ s ∈ s28_Z,SliceProp true s28_R s28_T s:=by
 intro s hs;simp only [s28_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def s28_C:=uC [0x480800e01802804006008008000a]
def s28_t:Tabs:=(s28_C.map (mkCut true s28_Z),[1,4,5,6,7,9,10,11,12,13,14,15,17,18,19],[0,2,3,8,16,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s28_tp:TabsP true s28_R s28_T s28_t:=mkTabsP (cutsGood s28_Z_ok (by decide+kernel)) (by decide+kernel)
def s28_PM:List Nat:=[2,16,32,64,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000]
def s28_QM:List Nat:=[1,4,8,0x100,0x10000,0x100000,0x200000,0x400000,0x800000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s28_C16:=toC16 s28_t.cuts
set_option maxHeartbeats 0 in
theorem s28_cfg:DagCfg true s28_R s28_T s28_E s28_t 10 0x1ffff 0x20000 (ofL [0x8000400020001,0x800040002000100,0x4000200010000,0x400020001000080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s28_PM s28_QM s28_C16:=mkDagCfg s28_B s28_tp (by decide+kernel)
def s28_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (65544,3) else (65537,3)) else (bif bt v 2 then (7,3) else (5,3))) else (bif bt v 1 then (65541,2) else (4,2)))
def s28s:=Packed.states g_in5 g_bank 12
def s28h:=Packed.hints s28_code
def s28_d_5:=s28s 1 [0x253279]
theorem s28_l_5:LevelN true s28_T 5 s28_d_5:=levelStep_fast (nx:=[]) (s28h 2 10 [1]) s28_cfg (LevelN_nil true s28_T 4) rfl (by decide+kernel)
def s28_x_5:=toC256 s28_d_5
def s28_d_6:=s28s 3 [0xc803d4fe53d]
theorem s28_l_6:LevelN true s28_T 6 s28_d_6:=levelStep_fast (nx:=s28_x_5) (s28h 9 10 [0x20d0aac2]) s28_cfg s28_l_5 rfl (by decide+kernel)
def s28_x_6:=toC256 s28_d_6
def s28_d_7:=s28s 1 [0xff]
theorem s28_l_7:LevelN true s28_T 7 s28_d_7:=levelStep_fast (nx:=s28_x_6) (s28h 3 10 [0xe93]) s28_cfg s28_l_6 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s28_L:LowN true s28_R s28_T 8:=lowSearch s28_B s28_l_7 (by decide+kernel)

def s29_T:Nat:=0x2eaeeea02eaeeea
def s29_R:List Nat:=[0,1,2,3,4]
def s29_E:List (Nat×Nat×Nat):=[(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,10,26)]
theorem s29_B:baseOK s29_T s29_R s29_E=true:=by decide+kernel
theorem s29_s_0:SliceProp true s29_R s29_T (0xf000f000f000f00,3,[0,1,4],false):=mkSlice (w:=8) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_1:SliceProp true s29_R s29_T (0xc0c0c0c0c0c0c0c,3,[0,3,4],false):=mkSlice (w:=2) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_2:SliceProp true s29_R s29_T (0x4444444444444444,3,[2,3,4],false):=mkSlice (w:=2) s29_B s2_B s2_L (by decide+kernel)
theorem s29_s_3:SliceProp true s29_R s29_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s29_B s11_B s11_L (by decide+kernel)
theorem s29_s_4:SliceProp true s29_R s29_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s29_B s10_B s10_L (by decide+kernel)
def s29_Z:List SliceD:=[(0xf000f000f000f00,3,[0,1,4],false),(0xc0c0c0c0c0c0c0c,3,[0,3,4],false),(0x4444444444444444,3,[2,3,4],false),(0x5555555555555555,4,[1,2,3,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false)]
theorem s29_Z_ok:∀ s ∈ s29_Z,SliceProp true s29_R s29_T s:=by
 intro s hs;simp only [s29_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s29_s_0
 · exact s29_s_1
 · exact s29_s_2
 · exact s29_s_3
 · exact s29_s_4
def s29_C:=uC [0x40060080080005]
def s29_t:Tabs:=(s29_C.map (mkCut true s29_Z),[1,3,5,6,7,9,10,11,13,14,15,17,19,21,22,23,25],[0,2,4,8,12,16,18,20,24,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s29_tp:TabsP true s29_R s29_T s29_t:=mkTabsP (cutsGood s29_Z_ok (by decide+kernel)) (by decide+kernel)
def s29_PM:List Nat:=[2,8,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000]
def s29_QM:List Nat:=[1,4,16,0x100,0x1000,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s29_C16:=toC16 s29_t.cuts
set_option maxHeartbeats 0 in
theorem s29_cfg:DagCfg true s29_R s29_T s29_E s29_t 5 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s29_PM s29_QM s29_C16:=mkDagCfg s29_B s29_tp (by decide+kernel)
def s29_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65539,4) else (6,4)) else (65541,3)) else (bif bt v 2 then (65537,3) else (10,3))) else (65544,1))
def s29s:=Packed.states g_in5 g_bank 12
def s29h:=Packed.hints s29_code
def s29_d_3:=s29s 4 [0x4d51d21c2764d081df47]
theorem s29_l_3:LevelN true s29_T 3 s29_d_3:=levelStep_fast (nx:=[]) (s29h 0 5 [0]) s29_cfg (LevelN_nil true s29_T 2) rfl (by decide+kernel)
def s29_x_3:=toC256 s29_d_3
def s29_d_4:=s29s 8 [0x595c26a372c412723dd1b84ec7a101828f0efb7]
theorem s29_l_4:LevelN true s29_T 4 s29_d_4:=levelStep_fast (nx:=s29_x_3) (s29h 7 5 [0x1f41b81d]) s29_cfg s29_l_3 rfl (by decide+kernel)
def s29_x_4:=toC256 s29_d_4
def s29_d_5:=s29s 13 [0x3be58fddf082b0b819007a89c03ee1200608059bf]
theorem s29_l_5:LevelN true s29_T 5 s29_d_5:=levelStep_fast (nx:=s29_x_4) (s29h 10 5 [0x69a45b8]) s29_cfg s29_l_4 rfl (by decide+kernel)
def s29_x_5:=toC256 s29_d_5
def s29_d_6:=s29s 1 [0xff]
theorem s29_l_6:LevelN true s29_T 6 s29_d_6:=levelStep_fast (nx:=s29_x_5) (s29h 7 5 [0x140]) s29_cfg s29_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s29_L:LowN true s29_R s29_T 7:=lowSearch s29_B s29_l_6 (by decide+kernel)

def s30_T:Nat:=0xeefaeefaeefaeefa
def s30_R:List Nat:=[0,1,2,3]
def s30_E:List (Nat×Nat×Nat):=[(0,0,1),(1,8,10),(2,0,4),(3,2,10)]
theorem s30_B:baseOK s30_T s30_R s30_E=true:=by decide+kernel
def s30_Z:List SliceD:=[]
theorem s30_Z_ok:∀ s ∈ s30_Z,SliceProp true s30_R s30_T s:=fun _ h=>by cases h
def s30_C:List (Nat×List (Nat×Nat×Nat)):=[]
def s30_t:Tabs:=(s30_C.map (mkCut true s30_Z),[1,3,4,5,6,7,9,10,11,13,14,15],[0,2,8,12])
theorem s30_tp:TabsP true s30_R s30_T s30_t:=mkTabsP (cutsGood s30_Z_ok (by decide)) (by decide+kernel)
def s30_PM:List Nat:=[2,8,16,32,64,0x80,0x200,0x400,0x800,0x2000,0x4000,0x8000]
def s30_QM:List Nat:=[1,4,0x100,0x1000]
def s30_C16:=toC16 s30_t.cuts
theorem s30_cfg:DagCfg true s30_R s30_T s30_E s30_t 0 15 16 0x111111111111 0xffffffffffff s30_PM s30_QM s30_C16:=mkDagCfg s30_B s30_tp (by decide+kernel)
def s30_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s30s:=Packed.states g_in4 g_bank 12
def s30h:=Packed.hints s30_code
def s30_d_3:=s30s 1 [0x7f]
theorem s30_l_3:LevelN true s30_T 3 s30_d_3:=levelStep_fast (nx:=[]) (s30h 0 0 [0]) s30_cfg (LevelN_nil true s30_T 2) rfl (by decide+kernel)
theorem s30_L:LowN true s30_R s30_T 4:=lowSearch s30_B s30_l_3 (by decide+kernel)

def s31_T:Nat:=0xeaeaffa8eaeaffa8
def s31_R:List Nat:=[0,1,2,3,4]
def s31_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,1,5),(3,0,8),(4,1,17)]
theorem s31_B:baseOK s31_T s31_R s31_E=true:=by decide+kernel
theorem s31_s_0:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false):=mkSlice (w:=4) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_1:SliceProp true s31_R s31_T (0x3333333333333333,4,[0,3,2,4],false):=mkSlice (w:=0) s31_B s17_B s17_L (by decide+kernel)
theorem s31_s_2:SliceProp true s31_R s31_T (0xcccccccccccccccc,4,[0,2,3,4],false):=mkSlice (w:=2) s31_B s30_B s30_L (by decide+kernel)
theorem s31_s_3:SliceProp true s31_R s31_T (0xf0f0f0f0f0f0f0f,4,[0,3,1,4],false):=mkSlice (w:=0) s31_B s17_B s17_L (by decide+kernel)
theorem s31_s_4:SliceProp true s31_R s31_T (0x5555555555555555,4,[1,2,3,4],false):=mkSlice (w:=0) s31_B s24_B s24_L (by decide+kernel)
def s31_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,4,[0,1,3,4],false),(0x3333333333333333,4,[0,3,2,4],false),(0xcccccccccccccccc,4,[0,2,3,4],false),(0xf0f0f0f0f0f0f0f,4,[0,3,1,4],false),(0x5555555555555555,4,[1,2,3,4],false)]
theorem s31_Z_ok:∀ s ∈ s31_Z,SliceProp true s31_R s31_T s:=by
 intro s hs;simp only [s31_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl
 · exact s31_s_0
 · exact s31_s_1
 · exact s31_s_2
 · exact s31_s_3
 · exact s31_s_4
def s31_C:=uC [0x40060080080005]
def s31_t:Tabs:=(s31_C.map (mkCut true s31_Z),[3,5,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29,30,31],[0,1,2,4,6,16,18,20,24,26,28])
set_option maxHeartbeats 0 in
theorem s31_tp:TabsP true s31_R s31_T s31_t:=mkTabsP (cutsGood s31_Z_ok (by decide+kernel)) (by decide+kernel)
def s31_PM:List Nat:=[8,32,0x80,0x100,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x80000,0x200000,0x400000,0x800000,0x2000000,0x8000000,0x20000000,0x40000000,0x80000000]
def s31_QM:List Nat:=[1,2,4,16,64,0x10000,0x40000,0x100000,0x1000000,0x4000000,0x10000000]
def s31_C16:=toC16 s31_t.cuts
set_option maxHeartbeats 0 in
theorem s31_cfg:DagCfg true s31_R s31_T s31_E s31_t 5 0x7ff 0x800 (ofL [0x80100200400801,0x4008010020040,0x100200400801002,0x10020040080]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7ffffffffffff]) s31_PM s31_QM s31_C16:=mkDagCfg s31_B s31_tp (by decide+kernel)
def s31_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (65537,4) else (10,4)) else (bif bt v 3 then (5,4) else (4,4))) else (65541,2)) else (65544,1))
def s31s:=Packed.states g_in5 g_bank 12
def s31h:=Packed.hints s31_code
def s31_d_3:=s31s 3 [0x9aa94292a9101b54d]
theorem s31_l_3:LevelN true s31_T 3 s31_d_3:=levelStep_fast (nx:=[]) (s31h 0 5 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl (by decide+kernel)
def s31_x_3:=toC256 s31_d_3
def s31_d_4:=s31s 14 [0x102f1dea04d54e2f540a4aac312459b436a3d109e585e203ee8f1d185e68bc4244f]
theorem s31_l_4:LevelN true s31_T 4 s31_d_4:=levelStep_fast (nx:=s31_x_3) (s31h 6 5 [0x8b6bf]) s31_cfg s31_l_3 rfl (by decide+kernel)
def s31_x_4:=toC256 s31_d_4
def s31_d_5:=s31s 10 [0xfa9fbde58fdef100200fb8480182093f]
theorem s31_l_5:LevelN true s31_T 5 s31_d_5:=levelStep_fast (nx:=s31_x_4) (s31h 17 5 [0x1f70f09fb8a4d8]) s31_cfg s31_l_4 rfl (by decide+kernel)
def s31_x_5:=toC256 s31_d_5
def s31_d_6:=s31s 1 [0xff]
theorem s31_l_6:LevelN true s31_T 6 s31_d_6:=levelStep_fast (nx:=s31_x_5) (s31h 7 5 [0x643]) s31_cfg s31_l_5 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s31_L:LowN true s31_R s31_T 7:=lowSearch s31_B s31_l_6 (by decide+kernel)

def s32_T:Nat:=0xaefeae00aefeae
def s32_R:List Nat:=[0,1,2,3,4]
def s32_E:List (Nat×Nat×Nat):=[(0,0,1),(1,0,2),(2,2,6),(3,4,12),(4,9,25)]
theorem s32_B:baseOK s32_T s32_R s32_E=true:=by decide+kernel
theorem s32_s_0:SliceProp true s32_R s32_T (0x5555555555555555,5,[1,3,2,4],false):=mkSlice (w:=0) s32_B s23_B s23_L (by decide+kernel)
def s32_Z:List SliceD:=[(0x5555555555555555,5,[1,3,2,4],false)]
theorem s32_Z_ok:∀ s ∈ s32_Z,SliceProp true s32_R s32_T s:=by
 intro s hs;simp only [s32_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s32_s_0
def s32_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s32_t:Tabs:=(s32_C.map (mkCut true s32_Z),[1,2,3,5,7,9,10,11,12,13,14,15,17,18,19,21,23],[0,4,6,8,16,20,22,24,25,26,27,28,29,30,31])
set_option maxHeartbeats 0 in
theorem s32_tp:TabsP true s32_R s32_T s32_t:=mkTabsP (cutsGood s32_Z_ok (by decide+kernel)) (by decide+kernel)
def s32_PM:List Nat:=[2,4,8,32,0x80,0x200,0x400,0x800,0x1000,0x2000,0x4000,0x8000,0x20000,0x40000,0x80000,0x200000,0x800000]
def s32_QM:List Nat:=[1,16,64,0x100,0x10000,0x100000,0x400000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x40000000,0x80000000]
def s32_C16:=toC16 s32_t.cuts
set_option maxHeartbeats 0 in
theorem s32_cfg:DagCfg true s32_R s32_T s32_E s32_t 1 0x7fff 0x8000 (ofL [0x200040008001,0x200040008001,0x200040008001,0x200040008001,1]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0x7fff]) s32_PM s32_QM s32_C16:=mkDagCfg s32_B s32_tp (by decide+kernel)
def s32_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s32s:=Packed.states g_in5 g_bank 12
def s32h:=Packed.hints s32_code
def s32_d_5:=s32s 1 [0xff]
theorem s32_l_5:LevelN true s32_T 5 s32_d_5:=levelStep_fast (nx:=[]) (s32h 0 1 [0]) s32_cfg (LevelN_nil true s32_T 4) rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem s32_L:LowN true s32_R s32_T 6:=lowSearch s32_B s32_l_5 (by decide+kernel)

def s33_T:Nat:=0x88b888b888b888b8
def s33_R:List Nat:=[0,1,2,3]
def s33_E:List (Nat×Nat×Nat):=[(0,2,3),(1,1,3),(2,0,4),(3,4,12)]
theorem s33_B:baseOK s33_T s33_R s33_E=true:=by decide+kernel
theorem s33_s_0:SliceProp true s33_R s33_T (0xf0f0f0f0f0f0f0f0,3,[3,1,0],true):=mkSlice (w:=4) s33_B s2_B s2_L (by decide+kernel)
def s33_Z:List SliceD:=[(0xf0f0f0f0f0f0f0f0,3,[3,1,0],true)]
theorem s33_Z_ok:∀ s ∈ s33_Z,SliceProp true s33_R s33_T s:=by
 intro s hs;simp only [s33_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 subst hs;exact s33_s_0
def s33_C:List (Nat×List (Nat×Nat×Nat)):=[(0,[])]
def s33_t:Tabs:=(s33_C.map (mkCut true s33_Z),[3,4,5,7,11,15],[0,1,2,6,8,9,10,12,13,14])
theorem s33_tp:TabsP true s33_R s33_T s33_t:=mkTabsP (cutsGood s33_Z_ok (by decide+kernel)) (by decide+kernel)
def s33_PM:List Nat:=[8,16,32,0x80,0x800,0x8000]
def s33_QM:List Nat:=[1,2,4,64,0x100,0x200,0x400,0x1000,0x2000,0x4000]
def s33_C16:=toC16 s33_t.cuts
theorem s33_cfg:DagCfg true s33_R s33_T s33_E s33_t 1 0x3ff 0x400 0x4010040100401 0xfffffffffffffff s33_PM s33_QM s33_C16:=mkDagCfg s33_B s33_tp (by decide+kernel)
def s33_code (v:Nat):Nat×Nat:=(bif bt v 0 then (65536,1) else (65536,1))
def s33s:=Packed.states g_in4 g_bank 12
def s33h:=Packed.hints s33_code
def s33_d_3:=s33s 1 [0x7f]
theorem s33_l_3:LevelN true s33_T 3 s33_d_3:=levelStep_fast (nx:=[]) (s33h 0 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl (by decide+kernel)
theorem s33_L:LowN true s33_R s33_T 4:=lowSearch s33_B s33_l_3 (by decide+kernel)

def stop_T:Nat:=0x3f353fd53f203a80
def stop_R:List Nat:=[0,1,2,3,4,5]
def stop_E:List (Nat×Nat×Nat):=[(0,6,7),(1,5,7),(2,3,7),(3,1,9),(4,5,21),(5,0,32)]
theorem stop_B:baseOK stop_T stop_R stop_E=true:=by decide+kernel
theorem stop_s_0:SliceProp true stop_R stop_T (0xa000a000000000,3,[1,4],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_1:SliceProp true stop_R stop_T (0xa0a000000000,3,[1,3],false):=mkSlice (w:=37) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_2:SliceProp true stop_R stop_T (0x888800000000,3,[2,3],false):=mkSlice (w:=35) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_3:SliceProp true stop_R stop_T (0xf000f000f000f0,6,[5,0,1,4],false):=mkSlice (w:=4) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_4:SliceProp true stop_R stop_T (0xf000f000000000,4,[1,4,0],true):=mkSlice (w:=36) stop_B s18_B s18_L (by decide+kernel)
theorem stop_s_5:SliceProp true stop_R stop_T (0x88888888,4,[3,4,2],false):=mkSlice (w:=3) stop_B s4_B s4_L (by decide+kernel)
theorem stop_s_6:SliceProp true stop_R stop_T (0xff000000ff0000,5,[5,2,0,1],false):=mkSlice (w:=16) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_7:SliceProp true stop_R stop_T (0x33000000330000,3,[2,5,0],false):=mkSlice (w:=16) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_8:SliceProp true stop_R stop_T (0xa0a0a0a000000000,4,[3,4,1],false):=mkSlice (w:=37) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_9:SliceProp true stop_R stop_T (0x5555555555555555,7,[5,3,4,2,1],false):=mkSlice (w:=0) stop_B s29_B s29_L (by decide+kernel)
theorem stop_s_10:SliceProp true stop_R stop_T (0x3333333333333333,7,[3,2,4,5,0],false):=mkSlice (w:=0) stop_B s31_B s31_L (by decide+kernel)
theorem stop_s_11:SliceProp true stop_R stop_T (0xcccc0000cccc,6,[5,0,2,3],false):=mkSlice (w:=2) stop_B s16_B s16_L (by decide+kernel)
theorem stop_s_12:SliceProp true stop_R stop_T (0xf0f00000f0f0,6,[5,0,3,1],false):=mkSlice (w:=4) stop_B s15_B s15_L (by decide+kernel)
theorem stop_s_13:SliceProp true stop_R stop_T (0xcc00cc00cc00cc,5,[5,2,0,4],false):=mkSlice (w:=2) stop_B s23_B s23_L (by decide+kernel)
theorem stop_s_14:SliceProp true stop_R stop_T (0x3333000033330000,4,[3,2,5,0],false):=mkSlice (w:=16) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_15:SliceProp true stop_R stop_T (0xc0c0c0c0c0c0c0c,4,[3,5,4,0],false):=mkSlice (w:=2) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_16:SliceProp true stop_R stop_T (0x30003000300030,3,[4,5,0],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_17:SliceProp true stop_R stop_T (0x5500550055005500,4,[4,5,2,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_18:SliceProp true stop_R stop_T (0xf0000000f0,3,[1,5,0],false):=mkSlice (w:=4) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_19:SliceProp true stop_R stop_T (0x550000005500,3,[5,2,1],false):=mkSlice (w:=8) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_20:SliceProp true stop_R stop_T (0xaaaaaaaa00000000,6,[3,4,2,1],false):=mkSlice (w:=33) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_21:SliceProp true stop_R stop_T (0xff00ff00000000,6,[1,4,0,2],true):=mkSlice (w:=32) stop_B s21_B s21_L (by decide+kernel)
theorem stop_s_22:SliceProp true stop_R stop_T (0x55005500,3,[4,2,1],false):=mkSlice (w:=8) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_23:SliceProp true stop_R stop_T (0x505000005050,3,[5,3,1],false):=mkSlice (w:=4) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_24:SliceProp true stop_R stop_T (0xff000000000000,3,[1,0,2],true):=mkSlice (w:=48) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_25:SliceProp true stop_R stop_T (0xc0c00000c0c,3,[3,5,0],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_26:SliceProp true stop_R stop_T (0xcc000000cc,3,[2,5,0],false):=mkSlice (w:=2) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_27:SliceProp true stop_R stop_T (0xff00,3,[0,2,1],false):=mkSlice (w:=8) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_28:SliceProp true stop_R stop_T (0x303030303030303,4,[3,5,4,0],false):=mkSlice (w:=0) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_29:SliceProp true stop_R stop_T (0xa000a0,3,[1,4],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_30:SliceProp true stop_R stop_T (0x30300000303,3,[3,5,0],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_31:SliceProp true stop_R stop_T (0xf0f00000f0f,3,[3,5,0],false):=mkSlice (w:=0) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_32:SliceProp true stop_R stop_T (0x5050505050505050,4,[5,3,4,1],false):=mkSlice (w:=4) stop_B s27_B s27_L (by decide+kernel)
theorem stop_s_33:SliceProp true stop_R stop_T (0xcccccccccccccccc,8,[5,0,3,4,2],false):=mkSlice (w:=2) stop_B s26_B s26_L (by decide+kernel)
theorem stop_s_34:SliceProp true stop_R stop_T (0xcc00cc00000000,3,[4,0,2],true):=mkSlice (w:=34) stop_B s14_B s14_L (by decide+kernel)
theorem stop_s_35:SliceProp true stop_R stop_T (0xf0f0f0f0f0f0f0f0,8,[5,0,3,4,1],false):=mkSlice (w:=4) stop_B s28_B s28_L (by decide+kernel)
theorem stop_s_36:SliceProp true stop_R stop_T (0xff00ff00ff00ff,8,[5,2,0,1,4],false):=mkSlice (w:=0) stop_B s25_B s25_L (by decide+kernel)
theorem stop_s_37:SliceProp true stop_R stop_T (0xaaaa000000000000,3,[3,2,1],false):=mkSlice (w:=49) stop_B s2_B s2_L (by decide+kernel)
theorem stop_s_38:SliceProp true stop_R stop_T (0x8888,3,[2,3],false):=mkSlice (w:=3) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_39:SliceProp true stop_R stop_T (0x3030303030303030,4,[3,4,5,0],false):=mkSlice (w:=4) stop_B s30_B s30_L (by decide+kernel)
theorem stop_s_40:SliceProp true stop_R stop_T (0xa0a0,3,[1,3],false):=mkSlice (w:=5) stop_B s0_B s0_L (by decide+kernel)
theorem stop_s_41:SliceProp true stop_R stop_T (0xf000f0,4,[0,1,4],false):=mkSlice (w:=4) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_42:SliceProp true stop_R stop_T (0xffff000000000000,4,[1,2,0,3],true):=mkSlice (w:=48) stop_B s33_B s33_L (by decide+kernel)
theorem stop_s_43:SliceProp true stop_R stop_T (0xaaaaaaaa,6,[3,4,2,1],false):=mkSlice (w:=1) stop_B s6_B s6_L (by decide+kernel)
theorem stop_s_44:SliceProp true stop_R stop_T (0x55555555,4,[3,4,2,1],false):=mkSlice (w:=0) stop_B s11_B s11_L (by decide+kernel)
theorem stop_s_45:SliceProp true stop_R stop_T (0xffff0000ffff,9,[5,0,3,2,1],false):=mkSlice (w:=0) stop_B s20_B s20_L (by decide+kernel)
theorem stop_s_46:SliceProp true stop_R stop_T (0x333300003333,4,[3,5,2,0],false):=mkSlice (w:=0) stop_B s17_B s17_L (by decide+kernel)
theorem stop_s_47:SliceProp true stop_R stop_T (0xa0a0a0a0,4,[3,4,1],false):=mkSlice (w:=5) stop_B s5_B s5_L (by decide+kernel)
theorem stop_s_48:SliceProp true stop_R stop_T (0xff000000ff00,4,[0,5,2,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_49:SliceProp true stop_R stop_T (0xcccc,4,[0,2,3],false):=mkSlice (w:=2) stop_B s1_B s1_L (by decide+kernel)
theorem stop_s_50:SliceProp true stop_R stop_T (0xffffffff,10,[0,3,4,2,1],false):=mkSlice (w:=0) stop_B s13_B s13_L (by decide+kernel)
theorem stop_s_51:SliceProp true stop_R stop_T (0xffff,7,[0,3,2,1],false):=mkSlice (w:=0) stop_B s3_B s3_L (by decide+kernel)
theorem stop_s_52:SliceProp true stop_R stop_T (0xcccccccc,6,[0,3,4,2],false):=mkSlice (w:=2) stop_B s9_B s9_L (by decide+kernel)
theorem stop_s_53:SliceProp true stop_R stop_T (0xffff0000ffff0000,6,[3,5,0,2,1],false):=mkSlice (w:=16) stop_B s32_B s32_L (by decide+kernel)
theorem stop_s_54:SliceProp true stop_R stop_T (0xf0f0,4,[0,3,1],false):=mkSlice (w:=4) stop_B s7_B s7_L (by decide+kernel)
theorem stop_s_55:SliceProp true stop_R stop_T (0xff00ff00,4,[0,4,2,1],false):=mkSlice (w:=8) stop_B s10_B s10_L (by decide+kernel)
theorem stop_s_56:SliceProp true stop_R stop_T (0xf0f0f0f0,6,[0,3,4,1],false):=mkSlice (w:=4) stop_B s8_B s8_L (by decide+kernel)
theorem stop_s_57:SliceProp true stop_R stop_T (0xffff0000,4,[3,0,2,1],false):=mkSlice (w:=16) stop_B s12_B s12_L (by decide+kernel)
theorem stop_s_58:SliceProp true stop_R stop_T (0xaaaa0000,3,[3,2,1],false):=mkSlice (w:=17) stop_B s2_B s2_L (by decide+kernel)
def stop_Z:List SliceD:=[(0xa000a000000000,3,[1,4],false),(0xa0a000000000,3,[1,3],false),(0x888800000000,3,[2,3],false),(0xf000f000f000f0,6,[5,0,1,4],false),(0xf000f000000000,4,[1,4,0],true),(0x88888888,4,[3,4,2],false),(0xff000000ff0000,5,[5,2,0,1],false),(0x33000000330000,3,[2,5,0],false),(0xa0a0a0a000000000,4,[3,4,1],false),(0x5555555555555555,7,[5,3,4,2,1],false),(0x3333333333333333,7,[3,2,4,5,0],false),(0xcccc0000cccc,6,[5,0,2,3],false),(0xf0f00000f0f0,6,[5,0,3,1],false),(0xcc00cc00cc00cc,5,[5,2,0,4],false),(0x3333000033330000,4,[3,2,5,0],false),(0xc0c0c0c0c0c0c0c,4,[3,5,4,0],false),(0x30003000300030,3,[4,5,0],false),(0x5500550055005500,4,[4,5,2,1],false),(0xf0000000f0,3,[1,5,0],false),(0x550000005500,3,[5,2,1],false),(0xaaaaaaaa00000000,6,[3,4,2,1],false),(0xff00ff00000000,6,[1,4,0,2],true),(0x55005500,3,[4,2,1],false),(0x505000005050,3,[5,3,1],false),(0xff000000000000,3,[1,0,2],true),(0xc0c00000c0c,3,[3,5,0],false),(0xcc000000cc,3,[2,5,0],false),(0xff00,3,[0,2,1],false),(0x303030303030303,4,[3,5,4,0],false),(0xa000a0,3,[1,4],false),(0x30300000303,3,[3,5,0],false),(0xf0f00000f0f,3,[3,5,0],false),(0x5050505050505050,4,[5,3,4,1],false),(0xcccccccccccccccc,8,[5,0,3,4,2],false),(0xcc00cc00000000,3,[4,0,2],true),(0xf0f0f0f0f0f0f0f0,8,[5,0,3,4,1],false),(0xff00ff00ff00ff,8,[5,2,0,1,4],false),(0xaaaa000000000000,3,[3,2,1],false),(0x8888,3,[2,3],false),(0x3030303030303030,4,[3,4,5,0],false),(0xa0a0,3,[1,3],false),(0xf000f0,4,[0,1,4],false),(0xffff000000000000,4,[1,2,0,3],true),(0xaaaaaaaa,6,[3,4,2,1],false),(0x55555555,4,[3,4,2,1],false),(0xffff0000ffff,9,[5,0,3,2,1],false),(0x333300003333,4,[3,5,2,0],false),(0xa0a0a0a0,4,[3,4,1],false),(0xff000000ff00,4,[0,5,2,1],false),(0xcccc,4,[0,2,3],false),(0xffffffff,10,[0,3,4,2,1],false),(0xffff,7,[0,3,2,1],false),(0xcccccccc,6,[0,3,4,2],false),(0xffff0000ffff0000,6,[3,5,0,2,1],false),(0xf0f0,4,[0,3,1],false),(0xff00ff00,4,[0,4,2,1],false),(0xf0f0f0f0,6,[0,3,4,1],false),(0xffff0000,4,[3,0,2,1],false),(0xaaaa0000,3,[3,2,1],false)]
theorem stop_Z_ok:∀ s ∈ stop_Z,SliceProp true stop_R stop_T s:=by
 intro s hs;simp only [stop_Z,List.mem_cons,List.not_mem_nil,or_false] at hs
 rcases hs with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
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
def stop_C:=uC [0xbc4189684b90622d05c40c48480c8504088322120c25a22a4188b41602b20121440848c15102121052416484141031231062424124841382604a0902049190710908124208c624818220420800f81e03a0700d81a0320600b81620d2144184240a8140260480881001e0380680c0160280480800e018028040060080080043,0x20482d1083720425a2084b46588251083628c19008166440c10288c818205108c592d10620c45a3084b4204968c490b10525a41c4d42044191683405a4164b4458831169860828c833220c20e4120cc4188600b906232184212416424824848c490c18620c40641a828188c590c20120d4143104901804090622d26,0x8c8c8002b2d20725a10045465c82d1684113308220e4643161028b48309208a90623238c1050951908642084188b4620998c412d29b19008166441c4b4620831168ca901a0a30209519066462e20a320cc861c96840904a2108220c46422e4188b4264a08641991830c8002b2d08120b45a12a4188c81c04a10622d1d,0x4304546419688c84a8c833220c08146420a4188c8654819108c808a8403323071151906641223108cc2044151680a082a3208120e45a232118326cc88504151900a906232194105464232118320cc8414839190408c422d11520444241830882465c4151910708322d20825a22a308824c08640205990c800288332d1a,0x604118320cc8418831191070c5a3220e26460012a320cc861c998c5906232119017190664604320306cc86008311910590622d10220c4641024108b48309914d8c8080b3230c09520066421832000acb44682546419910a0c023220824820a12a320cc88388518b8828c9b3219328219066432e40e8c841c968cb88322d1b,0x4048311904b90623218320c4643084188c8208990c010723220e10646420a22a320cc8c30454201990c988a84033218720c46422a30e8b464c454641991810c8080b3220e20c46442e20a8c88009904010623219b09219066402e40e8c885061d1908b10623211520746432612a320cc8c0823064d9908d0c8002b2d1a,0x20882d1904c88b0c83323001151906642284188b4c5c0144199688a8402322140824641044128c846425464d9910a08322d18026442830a8c86108391910a0c4a32017184464232118320c242008391918a8c804033221718246412e3108b483861d1908a8c223211d08c0951908645186043201030c86188684a9072321a,0x8320c4647181325043210c866c05c6419918808a84633211909619066420a326320cc8650419168c98c8041332104188466128412884c042306419910a0c0a3211518246460020a320cc8a64418641991860828c9b3219b11608e6640284188c84548191088110d11618546423632000acb445481d168410c5a3218,0x61c831168cb84123219b11219066461812a320cc8054419169c608288a8c843208210546460420a320cc8458209191038c5a3211928619065a23212e320cc82049910110623210226430e4008c881c601190cd948082b3211908c20066420841c8b485c619190811063101150806644084188b42588311900b9072321a,0xc4041464d9910b082a322022641004cc25c82d1688b8c3a2d09520046432032e400cc820881d19082903a3219b11200565a21c22a320cc86502051908288a8c9b3221b28f10566440e4c861c9904604a8c833220918746432e4008c8c08a402359904704a8c833210529008d66420a42e304cc882c61d190821331a,0x9929010d6643064c86004151904c90b8c133220020c4643103088b4c4c45423199100082a3210220746462a320106cc8c082304459918608a84833230219018066462051a20acc8c30a444159908d0470c9b3211520e41273620a3263210c8c5c4146499908d0c80413321051854641004c86089908c8cb84933218,0x41c1028c86544151910a882a3230208c11266430a4168c88248311904c946088b3209518046423252011acc860082d1908304a8c833211921718266422a4008c8600825190c80cb84033218b26423402e320cc8191878828c833210526422e40e8b480062d1904908a8c133220326440a3168c84548391908d0470c83321b,0x1b09619066431240e8c8c1c4446419908313210220e46430420a8c841c998c1103a320992801906642024c8658415190810c3a3230219008266433650420acc841461d190c38c5a322042644164c860c81d19082902a3210520f46402e20a8c880841519181146082b3211909219066440020c8c88148311908c8c80413321c,0x1190941906644003088c8c08a304459908b082846b3211a09519366422c1028b4824615191c608284b8c843219720346433602e124cc860882d1908a902232300105193664232118404cc880862d1900a8c223230028c10566422a504320cc866c4582499910a040a3239530c1051908643284128c8628999010c3a3218,0x20720c46432e4048c885c4091908a8c023220018946442e1048c84186211690a0c5a2d20926430a40e8c86249910793208018b46420a504320cc8c0825464d9904a90123220720e46432840a8c8c08a302459908a84123211618746412c4128c882c8311918a0828c8b3218220946413232e400cc86109908c9400c83321c,0x60420a326cc825462d1918b882901332119197082664132326320cc82586051900b082a3209518346442e3088c885c601191810c808133230c11520066440a4c8614990828c1a320952034643084168c820c99082901a32082102464234122320cc8808419191000c2a3209510246432e2048c805441519082840a321b,0xc3825464d9908a040a2d1051814643024c8414835191c60829410c843230c105180664036504320cc843864c6419904b0c4a3220126412c2028c88242011904d146088b3219410146420a4028c825c62d1690a080a3210120746462e20a304cc826465c8099908a907a3220020e46420a12e320cc881062d190808412321a,0x20918446440030c8c88584191098b8828c1b3228c08c1116642044906248151908c946048b3220218546412c3168c8e08c304146421918b882901b3218220546410240e8c8e30464230642190ca100a3209911219066453220c326cc8808625190cf9810828c843220b20e46412a4168c8c30244601990c98c80c033218,0x1028c3a321852054644043088c864065c409991860828c933220626422a30c8c88544191090b8c1a32186264234124326cc88048311918708a84633230c11508c66421c22a118cc86008151908c8498c833230c11509266421c12a320cc841864c6419908288a8c133211520646442e1008c823864c641990c3903a3219,0x30e11508066432e4168c8c00a30445991c6082948046c3209418b46423432e120cc8e0823064c6421900b106232184266234518122cc8e3041485c60a1908708a84033220d20e4144283168c861062d1910693230510c19065a10440a8c865481d190890c8002b2d1162054641004168c8c48a304159904b100a3218,0x22a3068c88188311918988a84033230c1110826643021048c8c5c444609991010c3232072232124326cc847423064c6421908b100a3219009520266413232e224cc825483d190cd088802b2131008d11166423242e11ecc8c504148059908704a8c9b3231410518166423432e100cc846423044999181148086b3217,0x62e21a404cc881862d1918008a84633219011520066412a3048c8458605190c988b0c833211620d46422242e304cc825c82d1088b040a3211608218166422c20a102cc8c0825064199188146082b3230610c00565a12a504320cc880c831190870470c833209921710266432e4108b445461d1914d849080b3217,0x31708d202664232118222cc846485c2399908a84a8c83321190971936644041048c8800209190cb84023209a19720266422a4068c8c00a302459910190723218320e46402a4088b485861d1914c8c984033218410246402830a8c865c811191048c323229808d11166402a41c8c846464c6419918388a90033218,0xcd90b84033231211508c66420a2028c846424064d9904c8cb88133211909019066430c4168c84642546499908704b0c833231009519066411c22a320cc84642546099908288a90033239b29129010586433650e222cc827406c2546421908a841a3230c10518266443622c11ccc8c404348099918804690133215,0x11a19720266442e20c8b460481d190c808a901332115202464118326320cc8438a082319900a903a3221718b46442c3168c8054611168829498c0b3219410445a62a32020ccb4414a006419904a8c422d11919720266420a520302cc8054611048860c808332d21710646421c22a124cc84446402099918288a8c133218,0x4b90723201b116190664224320104cc8e30a44a404161918604a88933210120e46422c21c122cc8c504342459914d8c8100b3219f00b28219086443251e20acc864c014419969c618888a8464321052151826645182321182230c8414a4c235991010c123231410519066432e40c8c8c484542019908310422d15,0x448454201991890460c9b3211a08d09166442e30e8c8c042506419914d846088b3230c10508d6644084188c864c25c641991808460c9b3201b09410e66420c3168c8a6424c6419908708a8c9b3220420e46462e21a124cc8e6ca34a30416191c8146946082c3218818b45a32012a400cc826485c4399904708b0c833216,0x44445420199188046848b3211921708066460e32622a3210c846865c24d9918808290133208e11519366462222a118cc84384548019908c94904633209620d46423412c322cc8468234249990c98c804033221708346412222a304cc824485c6099904a10623208e09519366432e20c8c866c24864d990c588322d16,0xc8860c832d30f28110566461850220acc8c4ca0441599188140882b3211908c10266420a22a404cc88586151904088123231111508066422c20a122cc88104091904604a8c9b3211909520266423242e104cc8c404342459914c8490c133210c11719065a72661820a3210c8458c30414236190470cb90133215,0x1810cb84933211d00e28219086462422a304cc846cc186400161698b888840332105115092664336224320cb485460919189946882b3210c11919000585a23411a400cc8c54230809990828c4a3230c09520266432e1068c8c3ca444159918a8828c833211128219066442c3128c8e5c46423064e1918108a84633215,0x414640801990828cb90133211a19709266451852620acc8a3023c4459908288a8c1b323101050826642023168c88506211680a88222d09128219066423432612a3210c820c839190898c3a3311928419065a21850c320cb4c304148099908c903002b2109a19010266413422c11acc82646404099908d04a90133216,0x4146408099910d8830c9b3221618146462420a326cc846464020199146946082b3211119008066433652420acc886445823999146148882b32105092193664618222100cc8e3046425464219148948082b3211a08d1126641022088b4c4c414641990ca082a2d11211518266443022c11acc8c44414641991880828c833216,0x18e8c808a84043210519709266423212a306cc8c5441464d9908c84a901b3229028010566470061820a3210c8c44a304159918888a8c133228c28010566453611e222cc886c23c44599186082848b3221b09610e664234320100cc8c14454641990cd90b88333229910620266461820a21acc8e5c46423080a190c1040a3215,0x8b9430c832d31210519066442c3008c864c640454202190870488c833210528c09166471820a22a3050c846464061d968490c423330010510166423232612a3210c841425864199147149882b3228c29210566422432e104cc864065c80d9908888a8c133221418445a51c52020acc8448640201990828490c833215,0x28d29010566472e2321183210c8a6424860d991880828c033210e19709266410222a304cc866c2484099910d941082b3211a195092664130518222cc841424464199146148082b321050951936647282321183210c844465c2099914d8490c0b3211109519066433e22432000b0b4e3041464c6421908d046888b3214,0x8704a90133221b08f20266453211e404cc845425c6419918b0828c833211a08d20266461820a400cc8e08c40a304161908c946082b3230221708f66432642e100cc8a34a4c4159908884b8c833219b29310566422412a304cc88546191908884a8c133228f29110566461c12a320cc847466c2486421910b8c422d15,0x87146048b3221600510664222232e100cc8474c18640016169cd88290b8c143208e11119066451811c222cc84682588059908c8c810133230e10519066462020a11ccc82646408099908d04b0c0b3239710519319086460c218320cb4c5c2446099918108a8c833219710445a43651c20acc843824864d99189946082b3215,0x9d19309519086412622a320cc82486404099904888a8c833208c11619066461c20a326cc8230448641991880828c133230611519066443422c11acc8c30414249991cd940940082c3230411519066411c32e224cc823065c4499914e9878828c843230e11519066411822a320cc826ca3044599147949082b3214,0x18904608133207440c20c884a4ca4841599146181046088c3239130c1051908647041182243210c883060d04940940082b3228f29010566422432e100cc8430c186400161684608a8c9b3210e29208c66433e62420a3210c8c404142459908e84c8c98c843210e09219066451850420acc8a40a08415990460888c833215,0x38c11909719086421c32e126cc8c48430015968828cd8490c843221718b45a23a61820a3210c8c30c54414642190c588222d19b090190664134518122cc823844864d990460890c9b3238231410519086462020a11acc843885c201990470890c833228f29310566443612821ccc8c30c444146421904884a8c833214,0x70460822a3210c825c8011918808a8c033209718046471820a3204010c8e08230454642190c998b0c804143238c10509119086421800a20ccb4e082304446421914d886002b2d30c31010519086433e62020a3210c847826464c6421900f84c9410c843230c09118266411a32e404cc8e08c40454232190c984c9410c843213,0x61862e20a3210c8e08260a3044619147947082b3211720c44862012a300cc825c409191c30860c8002c2d38b00528219086462022a104cc826805c6419908f0470c98c843228c08e09166433e1243202050c8474264a0864219146046848b3219019710465a42e2088b4e08c40a30016191c10cd8490c843213,0x1c60828c810143238208c1971128647181322243210c8670c5c4146421908e84608a8c9c3230f31710519086473620a5043210c867cc404542321918618b0828c843211d19019708086471823242e1010c844464065c202190cf98908a84043238c3111150808644104188b464c46425c6421914e8c98c804043211,0x18f947948882c3221f28f29110586463e51852220b0c827406c4586421918e84988a8c843210e00510665a60011a222cc8c74a38a40416191cd946948082c3230f31310519086453e62020a11b0c823866c448642191861890828c843238f11909519086423420a12a3210c8e0823045464e191879888828c843211,0x26c448015909c60829400c843238c30511519086423a6181223210c8e38c104546421900a8c422d11d09928019086423a1305182230c8e50414454642191c608888a84043201928610c65a21c3361243210c8e404642308021908e8c808a84043211119011508086472061820a3210c8c30a3ca44416190cf98108a8c843212,0xe5446423064e1910a80288332139711119008086461860420a3210c8e08230458642190cf9880828c9c3239530c1110808647041182243270c8c30c004146421904e8cd8890c843231119011508086443e62e20a3210c864065c4199698004688933211d08c11219386423c1325043210c846464025480a190cd888002b2d12,0xe44464230642191cb88c8c804043239230c1051908647202321183210c8478c54640202190cf98a8c804043231310510d66462020a21acc8c1864061d96988146040b3231f08c11119086432613222c3210c8e48c304542021904b90422d38c10509619086423a1182223210c8e6044465c202191861898828c843212,0x8f1860488c843239710528219086472060a22a3050c8e6c414a00642190cf9838888c843211e09928019086423623a60c32000b4b4478640454202190c988c84b0c843239311908c19086422432022a1010c847423065c44a1908e84608a8c843239211908c19086462020a202cc8a7446864020219180046848b3211,0xc00a44415990cf88d0470c843221f30211508c86472c2321183210c8e54464230642191cb8828c810143209d19019710286423a11822c3210c8a7cc30414246191c808288a8c143231219708266471820a1243210c846420060d990cf88d0490c9c3238c1190921938641183362243210c8a0ca084159908e8cd8490c9c3212,0x1890c988a84043239028d29310586472e2321184010c8e4846423064e191c808c8460c9c3210528008d66463c32022a1010c8c48640454202191ca9880828c143221f30e11508c86472461822a1190c8478a6424c642190cf98988a84643239810519720286433e62422a1190c8e3046425480a1904f0c80cb88143211,0x14e8830c98c843230f31610519086443e13422c11b0c8c00a344159908e8460890c843219f30009519086472a61820a4050c844864065c2021918798a0828c843211631010508d86472a32000a20d0b4c3cc404146421908d0c804a90143231d19311508086473620a52011b0c8c002342499910f947949882c3211,0x8e8c988a8c843219b21b11608e8647001325182230c867c06ca08642190c988223310c11b19000585a61813a32012a4054c8c7c2302546421914d903002b2110c19000510685a23c32032e1010c8e50414254642191879890828c843211711928619085a73600a5043210c847866c248642190c998a8c804043211,0xa3066ca4c4161908c8c98c830928c19b29010586403823212a3210c904ce30414254642991c988c84610043201b19328219086420a2323263210c841445425464219188988146082c3211708e10c66621c22a404cc900823066c4486429910d84b8c033208e19709266411a32e124cc8464a00415992081c608284a8c853212,0x474c08a304461920608288c9410c853241d10c306190005a5a2023008c8274a30230446191010c023240239411908c190a6482e20a2325043214c841464c2546421908288c9410c84321012121003068c9008e4046423064e9910004023238c380119095190a6422a2325043210c8800609190080c2a3412,0x828c988a8c843239028128010586470051a51820b0c806c24860d991cc8861430c842d11a38c105095190a6420212a404cc907c41464c454642991cb88284a8c843212108c19b112190a6470051a52620b0c8a6c2086059918e8071410c843239010528008d8644041008c8414264a00642192011c81860828c853211,0x60c849c0148948082c3220018046461870062220a3214c8c30e00c54414642990d19c908c8460c853239b1051902008642222325043210c861c621199c60888cb84143210220c44881823a11812a3214c8e6c024a086421920608c8c804a90153210510120266412c204402cc868cc48640454202991c608288a8c9c3212,0x38031110519086411c32612a3210c82382644586421909084604c88b0c853212108c193095190a6470262022a1190c867c46823864e192011cb88c8460c9d3208c19309519086411813222c3210c8e6c41464080a1920608288c8490c853239710511519386423c11c22a3270c8414464248642190808cb90133210,0x10619309519086451860011a1230c8414a0c2359900b0c2a3238c10528008d86472e20a1243210c8e8cc3cc44414642991c61cb88c8460c85323a330c311105190a6483e20a32612a3214c8804409191ca9ca08c8460c853212209d190197102a6421822e50c3210b4e5c4142446421904708c8c98c843210,0x11a10509119086423422212a3210c8e00c544146421908d1c60828488c85322a130f314105190a6483e62a62820a3214c860020d1914c8418c033231531410519086480062a62820a3214c8e1c4442546421908104a8c1b3238c1051972028648187222321183214c8478c5c44460a190d19c808c8460c853210,0x54261e62e20a3214c867cc404142461920620b88e84604a8c863241711d08c095190a6482823a11812a3214c8e4046423080a1918b98b0828c843211a11509519086474661862a20a3214c8e1c454254642191c6082946048c3240c105190115200a6434672020a5181234c8e40414a302461920608288a84a8c85320f,0x1c61cb88284a8c853208010246482623a11812a3214c90404742302546429908704c8c98c843240c105119193190a6481820a32612a3214c8850415168cd8880c832d11a10e0951908641003008c84382382546421918604704a8c843211e08e09519086461c11812a3210c8458c304142461918708e84604a8c853211,0x1cb9c008c84a8c853211a11909519086472a61820a3250c8468e304642546429918184684933211e09919010286423a32022a4050c8468e00464254642991c608288a84943238c10511520086481c63e20c12a3214c8c184400159680d90b08733231f10609519086471e20a12a3210c8e3044465c20219186188082886c3211,0x2060828c808a90153240c105119096190a6420a23212c3210c86648180159094d8cc903002c2141f105190115202a6421c23212c3210c868ce4041465c80a991c388c84a8c843219f31010520286413a32012a4050c8e5c4642546421908a8c1a0938c28128010586470623212a3210c841464045480a191c80828cb90143211,0x83671852252020b4c841445425c642190d19cd948948082d3231131410519086480062262820a3214c845446425c642191478cd948082c3210e11909219386481852233652020b4c8a4466ca40416192001488cd948082d3241c29119b290105a648047202321183214c8e5c41425864219188180082880c320f,0x10511928019086461843e51e52220b4c8c44c5c414642191c608288a901432400311317105190a6483623a1183263214c8c0ca4441599146180148882c3240c105099280190a6481862262820a3214c907cc44c50414642991c388a84b8c843239710509219386423c53011a2230c8e00a34a404161920608288a84b8c853210,0x1c9146149882c3209b09a28c11186420a32612e3210c8a3c66ca4c416190c808090133211e09928c11186481820a2325003214c807cc384546421920f84c84c146088d3219f29329210586452633652420b0c868ca4c66ca484169904c84c146088c3210e08e11519086483e20a32612e3214c84782384546421908090123211,0x10c11b306190005a5a13a0365043210c8c1c4144546421918208288a8c843238f10511519086464671820a22a3214c8c48c5c41464e191909c608288a8c853210e10120266470e22212e3210c823026465c44a191c61cb88288a8c853200709928219086472e20a22a3210c8e3ce504144546429920618898b8828c853210,0x4e90d947882c3211e091115190864032118320c24e5c46425464e1914790d947082c3238030511519086472e20a12a3270c846843825464e1920f98298208a8c853230328d10566460a60822a3210c860c40919189989146082c3239710528019086483e62262051820b4c8c48c5c414642190870c988a8c843211,0x47424c4546421918398308a8c843211a10e09119086420a32022a4010c84384642486421908e90d947882c3206]
def stop_t:Tabs:=(stop_C.map (mkCut true stop_Z),[7,9,11,12,13,21,24,25,26,27,28,29,32,34,36,38,39,40,41,42,43,44,45,48,50,52,53,56,57,58,59,60,61],[0,1,2,3,4,5,6,8,10,14,15,16,17,18,19,20,22,23,30,31,33,35,37,46,47,49,51,54,55,62,63])
set_option maxHeartbeats 0 in
theorem stop_tp:TabsP true stop_R stop_T stop_t:=mkTabsP (cutsGood stop_Z_ok (by decide+kernel)) (by decide+kernel)
def stop_PM:List Nat:=[0x80,0x200,0x800,0x1000,0x2000,0x200000,0x1000000,0x2000000,0x4000000,0x8000000,0x10000000,0x20000000,0x100000000,0x400000000,0x1000000000,0x4000000000,0x8000000000,0x10000000000,0x20000000000,0x40000000000,0x80000000000,0x100000000000,0x200000000000,0x1000000000000,0x4000000000000,0x10000000000000,0x20000000000000,0x100000000000000,0x200000000000000,0x400000000000000,0x800000000000000,0x1000000000000000,0x2000000000000000]
def stop_QM:List Nat:=[1,2,4,8,16,32,64,0x100,0x400,0x4000,0x8000,0x10000,0x20000,0x40000,0x80000,0x100000,0x400000,0x800000,0x40000000,0x80000000,0x200000000,0x800000000,0x2000000000,0x400000000000,0x800000000000,0x2000000000000,0x8000000000000,0x40000000000000,0x80000000000000,0x4000000000000000,0x8000000000000000]
def stop_C16:=toC16 stop_t.cuts
set_option maxHeartbeats 0 in
theorem stop_cfg:DagCfg true stop_R stop_T stop_E stop_t 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16:=mkDagCfg stop_B stop_tp (by decide+kernel)
def stop_code (v:Nat):Nat×Nat:=(bif bt v 0 then (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (bif bt v 9 then (bif bt v 10 then (bif bt v 11 then (65540,12) else (65538,12)) else (65539,11)) else (64,10)) else (106,9)) else (bif bt v 8 then (89,9) else (81,9))) else (bif bt v 7 then (bif bt v 8 then (73,9) else (70,9)) else (bif bt v 8 then (66,9) else (63,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (62,9) else (61,9)) else (bif bt v 8 then (60,9) else (58,9))) else (bif bt v 7 then (bif bt v 8 then (57,9) else (56,9)) else (bif bt v 8 then (55,9) else (54,9))))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (52,9) else (50,9)) else (bif bt v 8 then (49,9) else (48,9))) else (bif bt v 7 then (bif bt v 8 then (47,9) else (46,9)) else (bif bt v 8 then (44,9) else (42,9)))) else (bif bt v 6 then (bif bt v 7 then (bif bt v 8 then (41,9) else (38,9)) else (bif bt v 8 then (29,9) else (8,9))) else (bif bt v 7 then (87,8) else (53,8))))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (51,8) else (45,8)) else (bif bt v 7 then (43,8) else (40,8))) else (bif bt v 6 then (bif bt v 7 then (39,8) else (37,8)) else (bif bt v 7 then (36,8) else (35,8)))) else (bif bt v 5 then (bif bt v 6 then (bif bt v 7 then (33,8) else (32,8)) else (bif bt v 7 then (27,8) else (26,8))) else (bif bt v 6 then (bif bt v 7 then (24,8) else (4,8)) else (34,7))))) else (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (31,7) else (30,7)) else (bif bt v 6 then (28,7) else (25,7))) else (bif bt v 5 then (bif bt v 6 then (22,7) else (21,7)) else (bif bt v 6 then (20,7) else (19,7)))) else (bif bt v 4 then (bif bt v 5 then (bif bt v 6 then (18,7) else (16,7)) else (23,6)) else (bif bt v 5 then (17,6) else (15,6))))) else (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (bif bt v 5 then (13,6) else (12,6)) else (bif bt v 5 then (11,6) else (7,6))) else (bif bt v 4 then (bif bt v 5 then (5,6) else (2,6)) else (bif bt v 5 then (1,6) else (0,6)))) else (bif bt v 3 then (bif bt v 4 then (65544,5) else (65542,5)) else (bif bt v 4 then (65541,5) else (14,5))))) else (bif bt v 1 then (bif bt v 2 then (bif bt v 3 then (bif bt v 4 then (10,5) else (9,5)) else (bif bt v 4 then (6,5) else (3,5))) else (bif bt v 3 then (65543,4) else (65537,4))) else (65536,2)))
def stops:=Packed.states g_in6 g_bank 12
def stoph:=Packed.hints stop_code
def stop_d_4:=stops 18 [0x3e78c10c9f8181e0803f0282195888f05a182197084c00ec7e4082182173e80c3f60a15440f9ad05f2019423042e28fa22bcf63117c90fd9020509f2cfc4218f1dfa8c45f20a1007c83160440143113a1]
theorem stop_l_4:LevelN true stop_T 4 stop_d_4:=levelStep_fast (nx:=[]) (stoph 0 1487 [0]) stop_cfg (LevelN_nil true stop_T 3) rfl (by decide+kernel)
def stop_x_4:=toC256 stop_d_4
abbrev stopL5:=LevelN true stop_T 5
theorem stopg5 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 4 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_4 Wp hs=true):stopL5 Wp:=levelStep_fast (nx:=stop_x_4) hs stop_cfg stop_l_4 rfl h
def stopd5_0:=stops 48 [0x21e245cc4fce52443220b01fb539050c469a1a04d04ba7d315e88045cc412e82b4fc18921800fd2110e345a921104ba7e310021b4810c635220fe65a1fb47b8bf24b48440c7c5882cc4eb009c13055bc3e89f157846147c1c8c00d2617d8cc362fb633200a1007ca3040a306c9f0ccc06dd86c6005662c18c83b041211801393,0xc00d62fa30a3e1c839de0384f86a3144014310f8c718bc703b13e98a5397c18e0810db8625092e446006b105192e5da27e6a90062]
set_option maxHeartbeats 0 in
theorem stopl5_0:stopL5 stopd5_0:=stopg5 (stoph 8 1487 [0x2231089ff4318928239]) (by decide+kernel)
def stopd5_1:=stops 48 [0xec80502e6ca69080c0b2a72187ec1e685eabc41e85ff138c416aca90dc8ccde427d76811f5471f8a45860e750e42fee8a3c4480c1c7e9085fdc1801cc6319c86e7432a412f4dac43f789872089da38fc52331073b0e416ee310dc861c7e508211ce83f1483446e43f601902281c70c9c00e70748e3f0ece6251a4df1018013a3,0x29768c2d12fb8295598fe780df0018fe424ef2ad68193520880cb49c255edab8f4680a13e8c41034c0023d384d2188d16d7b2c5ebb2990743142937513]
set_option maxHeartbeats 0 in
theorem stopl5_1:stopL5 stopd5_1:=stopg5 (stoph 2 1487 [0x3f6912a]) (by decide+kernel)
def stopd5_2:=stops 48 [0x2cae0315c8c266d4a31c1c4c2d180dbb82c60671198d0e1a4f132d199b88c10e19e0644568102dd6046ce46608000c9d018595c062ad88c715130ac08c06dc5270c863cfb683d1819cc416ea72333718821c33c4488a2990010eb48c19602dc52a042f97011b3989814f110c7800c7e1894695180a55929814b1a088063cfad,0x61a4c1d20817313efb0fbac660c36860415c18131b804d8c007e13766ca2c982dc00294fa]
set_option maxHeartbeats 0 in
theorem stopl5_2:stopL5 stopd5_2:=stopg5 (stoph 1 1487 [0xffa]) (by decide+kernel)
def stopd5_3:=stops 48 [0x65a622f95a904d07867d311801598266320ec600693055c648d9fad66251d220880cb4017884c4b190762fd7130dd8c7119fa5a0439f9d926089eee623352b31817564002cbd8fc6230432c6a4f5500279b11940bd062b333f289df67150a5b80bd5810006c9f499819aa07c4ca31c4cfc6c662c518d2608fc2a03a40046cfb3,0x4bee0a55a521036c41a0284fd2121fb4085f6d077ee07845380418f0509f8c477ec39052ba0440142293c4229553905082]
set_option maxHeartbeats 0 in
theorem stopl5_3:stopL5 stopd5_3:=stopg5 (stoph 7 1489 [0x1c422411297037c]) (by decide+kernel)
def stopd5_4:=stops 48 [0xe05fdcc44d6e3219100e62337539043b8c86f5cc44d209954642fef060074882ae32c64fde29c340bfb8c45f2b5225f6813421f9f8c452a25f51c8217db8c416ae0a57f2c3e5b82977291801ac5a4651c8b25c163840dc343f6b412fb8295598fe74081bef211dfb81e1050b988efd8720a1052bc849dee0a65a0426768013a9,0x1100c79f252300398c614a0a6d4e4c0265c657c62940c799caf85c21fb98af7dc657ba]
set_option maxHeartbeats 0 in
theorem stopl5_4:stopL5 stopd5_4:=stopg5 (stoph 6 1491 [0x1044822512]) (by decide+kernel)
def stopd5_5:=stops 48 [0xe89044f1701fbfce1482050e83f8843f6d15290bb90187f108875627eb823b00e6262714c3927db431d893e4028e42cae029dc19195020628a053a70c43ae67230132e31102f9007e2904cc648e4600788885d6046018a29383218f3edb07217f7451d223014ad90821dd122837af2110e9aa410c790846dc5208c100029789,0x47a64c63a001e3781885da300c5542ca10187f0198a5c05eb8c410e41e127f359486f743c84fe2ca90431e4211b69498d]
set_option maxHeartbeats 0 in
theorem stopl5_5:stopL5 stopd5_5:=stopg5 (stoph 12 1494 [0x18e42397881be11e5411037c23c9]) (by decide+kernel)
def stopd5_6:=stops 48 [0xae6211b339301957193fdb17d6c5f4b17cec73f9c06fb94840da19c940dc621d9280b899fe58aca08eda18adc0fe9c4fb3c099807488c8cc81031414e7c4502ff88fc09f675082283014a9e0327f95985fda0c98c68985fdc1801ac42a319872be53fbb8c42fee02f411eb133fab823b391823de07d9e04cc02e8411019193a3,0x10c641d90bfe23f04c6661517189125c4c88e31a4608768b041bd72308da959808bb42c10ed320837]
set_option maxHeartbeats 0 in
theorem stopl5_6:stopL5 stopd5_6:=stopg5 (stoph 3 1500 [0x8a39]) (by decide+kernel)
def stopd5_7:=stops 48 [0x4c3c0919f85750365166085fee3233549b04385d5c3223b7017bd950268793d9c021e0b988f240259bb0c10cb262600763f24440c10c9f8c46ef198663003588bfe331c80316b0377062ab3047fd43b19a829d81e3a860f15466f631d9d223042ed1330005fe7c99041fd0629f019aa8d82301753f0cafb447aa7223b0188fb3,0x100a8f429624160392a05e912d99a00d1d82f41b2ccc8968766017a4fb3f0a83cc1b2cccc5e2bc108fc2467c0156507787c1d2828b2d96a0051e9ffd4d]
set_option maxHeartbeats 0 in
theorem stopl5_7:stopL5 stopd5_7:=stopg5 (stoph 16 1494 [0x1be634870230037c037c177c1774178017781770176c037c177c17682]) (by decide+kernel)
def stopd5_8:=stops 36 [0x8989b403918f0582195630a98c6919801d8fc085cb0c634243050b51903e6b31942d7de9711368073110b8a4a9f673128e2640e8c60059304982ae31f0366351bcb4319b40509f8c45f6966093200a13e88ca1230005d538c500e23d41e86041d2001029c189018165047a708619119db588264c6228f8e41188d1d84cc66abd,0x1f3c60864f80f0554ca12602ea7e1940388f527226d00e262195530a9945]
set_option maxHeartbeats 0 in
theorem stopl5_8:stopL5 stopd5_8:=stopg5 (stoph 10 1494 [0x5e005df05de05dd05dc05db094a176817602]) (by decide+kernel)
def stop_d_5:=(((stopd5_0++stopd5_1)++(stopd5_2++stopd5_3))++((stopd5_4++stopd5_5)++(stopd5_6++(stopd5_7++stopd5_8))))
theorem stop_l_5:stopL5 stop_d_5:=(LA (LA (LA stopl5_0 stopl5_1) (LA stopl5_2 stopl5_3)) (LA (LA stopl5_4 stopl5_5) (LA stopl5_6 (LA stopl5_7 stopl5_8))))
def stop_x_5:=toC256 stop_d_5
abbrev stopL6:=LevelN true stop_T 6
theorem stopg6 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 5 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_5 Wp hs=true):stopL6 Wp:=levelStep_fast (nx:=stop_x_5) hs stop_cfg stop_l_5 rfl h
def stopd6_0:=stops 48 [0x6fad6d7e29ec80df401f35c6287a7b043a3e313f09b90b0413e81f130b40836eb8fc6c58280480f53e6058283f18016cc12e8c7c040b058ec1aa319998dc027b09082dd2d98dc323d805a630a7c108090804e1b19e827d2b94346f69cd01a16747a50d00b9b821f405a3f008094e7193d98001113e5318b39829e2037618feb,0xf2d9d8284ccc80072b1379ad040eb0b19f1cbc100a306c9f735f98df18bd8c051b374098bf040a3a47c768114e65]
set_option maxHeartbeats 0 in
theorem stopl6_0:stopL6 stopd6_0:=stopg6 (stoph 48 1487 [0x52e11023020e1e34846302200f28f9fd59d01e60443c0f3081940225118e530f99c96a0884229b8930f32a0c34f184377]) (by decide+kernel)
def stopd6_1:=stops 48 [0x2e8e620a2b48f8141bfb2d91354406fe00f9acc722043afdd8fa0545f8206caa3e3b09b98e503e1b754b36619f0451345fa81f8c00e6719524086fec18e7130ec144547e3918cce331d8828e3608f602752ec32e2081f4ac6006a7192d8c31f10d022817d009c360eb06ca7b17da73200a1007cc6085f683bf07e0801444fbb,0x105ab10e18edc200051f9cc627e0913081d9f0001852706220c049462711f0301250c28fdc5032401]
set_option maxHeartbeats 0 in
theorem stopl6_1:stopL6 stopd6_1:=stopg6 (stoph 38 1493 [0x320c30148035c0dbf071814a2459fa77a8226c50c43bff0e9f024239523108bb37f0cdda08a3b4310ca3]) (by decide+kernel)
def stopd6_2:=stops 48 [0x8240ea3f5fd83cd0dc8a651b481206d87c48a75c6297071d261f18ccca32cec79ace46033d5b8228ca3f5fc977228bc1c7cea306f68e66067eaa623d6710479a729985c3200089e7e638caf211d7313029d4431e019c63066016ece62013601627298c4de927e0f34d45174377c1031cce33022ec7620a38d823d5c013a00fbb,0x903e8fd7fe4ee0ab80daaf0fa21233e755fe8047b8c294f24178c1170051f9c429a312a60ed001852738]
set_option maxHeartbeats 0 in
theorem stopl6_2:stopL6 stopd6_2:=stopg6 (stoph 32 1496 [0x1c1e5e11d4839fc77ff1d95f50ba181be7be70c23ef9fdfb0c048030c83]) (by decide+kernel)
def stopd6_3:=stops 48 [0x9cde0f4d008c7e87e3d3058b009062c141e9b082f63b2839ce505a9760859a82b3f19b26201e9b008a42c763d30cc0f452042cd0c7d33275a8020a594d04ec275b104ac3e63d6830f3da208dc28eb83cf70a3ed3608338983a40269e678c3e51d63b058b851c64e20cc00fc36f034acdd04227e0b170a38c9a0480006953b3,0x144147e091895441a99ce000b6a08531e806e7a4447a833]
set_option maxHeartbeats 0 in
theorem stopl6_3:stopL6 stopd6_3:=stopg6 (stoph 26 1498 [0x6f1741c13f37e1c05200ff005200520e5a089a6cd088708872014834387707]) (by decide+kernel)
def stopd6_4:=stops 48 [0x9003f54bb1088d391801cd6315e9207bb8e4316103598830dae41024401f2c5e8900c5f938b5072852327bf980df65a219e8345813f626642606672443611058457611559a18d182cf67a341639fce037dcb41a2e2072135cbf6200339ce261453d081b980ed41008818b4e392483744441e920018fd6242222f416000293b1,0x4e9269a1c722]
set_option maxHeartbeats 0 in
theorem stopl6_4:stopL6 stopd6_4:=stopg6 (stoph 37 1499 [0x74097e1125fe562bf208c6bf38938c497f9f2cf872704463bf5f92ff3fbf08afca30230]) (by decide+kernel)
def stopd6_5:=stops 48 [0x86d2040d953d09b92fc7c0d0a0b7283d47bb9b9294a3c079a0ed8f1e149d82414b63cd452549ebf040c758828ccb9258bf1f4a5072c291b011770212e39105091f633f9c06fb948800e3e00c4e07fcc28e110dc220b8457708aae6871a382cf7397ec44bae7210368160887d31240106e7c2202b54064c938d0a04480023d3b9,0xf063040]
set_option maxHeartbeats 0 in
theorem stopl6_5:stopL6 stopd6_5:=stopg6 (stoph 48 1509 [0x89648c4a2bfc75fe462512092289c523ac392fca27168e57fb125f94497e4bf218e439472d10e3138bc7395f80dc1b]) (by decide+kernel)
def stopd6_6:=stops 48 [0x162d9218d0414c07d531801b9c64f60a10094412e82b4f8e7802a2c71204861f98c11ec04e8f9e000bc6218d0f5908825d3e3985e5b8b0055e46006f125194f221bc703b114eb1cc47083b8824dcc4156e0f55c6981c120508a3ef10021b4608c9dd07e5cf0000649f388c2ee422063e730bcaea29d47a381671049e000293b5,0x7421b5732433b1f9c44086d9cc90c059e6337311eb7108baf3c01956711064]
set_option maxHeartbeats 0 in
theorem stopl6_6:stopL6 stopd6_6:=stopg6 (stoph 54 1499 [0x2fb01c5f539862fa1cc5f93ddbf9c3ce2f9818bf60be41a2f882fd02f482f29ec3ce2fd82f2018bf60bc60bf40bc40bc24fe7e1cd17e4345f90317e017dc9fdbe7e1c5e01dc5df0a3cfab5]) (by decide+kernel)
def stopd6_7:=stops 48 [0x818e67198117604258ec41471b0c9b011ec04eb1d906ab10e14b5c28e1014e723003378c8fc1eec061b3b048b04032ccca56e2072135cbf6200335cbe2828f8f40116539990c327bdc3cc3976801f1c5db704f071f8d59310039d8f5f3c0709f0dd086c7a0ff78d35420b40900b447270e42f237b147ce20d94be30004bcfd3,0xceccf41b28fd08ac0361e048d9e852d1fea0b3b1ebe]
set_option maxHeartbeats 0 in
theorem stopl6_7:stopL6 stopd6_7:=stopg6 (stoph 26 1532 [0x1101d401d4189448a271201d42c80ea4603a8029010870890774fc21]) (by decide+kernel)
def stopd6_8:=stops 48 [0xe970662e03ddc061b9c8245cc420ae3910e831a798826c039c86e585b8833cc437201c5a0b171ddc94784030e3f4c41a2e2072135cbf6200339c94d0c07eccf5035c800cd6208a071cf8301d8c05603a5884763c63d04db419938058b851c64e206b90019cc4c8aaf41ce23952d043908e7c7a0e711ca178e0d5c7a000c393b1,0x22db9894bdc0eab9cbf620]
set_option maxHeartbeats 0 in
theorem stopl6_8:stopL6 stopd6_8:=stopg6 (stoph 41 1538 [0x1bf278efcb7e42e308efcb7fa0e71df9657e029005b1bf0880a46fc9c11701e6345c110e41dce014834d]) (by decide+kernel)
def stopd6_9:=stops 48 [0x8c0bb58f506e7390a58e6356851e82ddc7221d026cd3c643cae520ce720b763d0c0d759c85fdc7e0818eb10519c6205aac0ecb9cbe837389e5244970a62e045dc14fb82c371c9405abc64212e3910e8a1a78c864dc047b809d71c882038fe2905ab821cc4e14d0e07ed8281c759c8c00e6b194f44cae722396a9042c500393b9,0x1ebb56820a08e3e5ca00738394f8212d88497]
set_option maxHeartbeats 0 in
theorem stopl6_9:stopL6 stopd6_9:=stopg6 (stoph 56 1542 [0x67e5ca0e30d0e6cea3dfcb941121864184caf8c200c240c2257d52a183c1838186018640e30c030b84ffc60d061603871854af8c280c260c246fc3d7c6110610060f060e37e3068305805b03060305851df9c63972]) (by decide+kernel)
def stopd6_10:=stops 48 [0x91401fa985cd2ba42030f847042d3147e392864b007c5329abc61ef677128ea64178c6007718c294f20932838fa723003738da11ec16ece680ee41260071f8c4a071c31f1cc1b2a7a6491cd0507431ca1354b47b239adda18722391c68fc5a0f3d0a191caf410f5c71f8b41ce0e5647c3d044ed1c7c5a331073a008a6638fbd,0x52149a2fa4180d93e2b854c42144f83a29361202f5c08149b817365320b8690639444213dd65816be453025834592028451f5c4526cae165692]
set_option maxHeartbeats 0 in
theorem stopl6_10:stopL6 stopd6_10:=stopg6 (stoph 63 1545 [0x398c400c3e0c420c440c420461d062102310030e068c3e07df3f3ea6fd8b1874187018781874161187008b988c2401fc544611007c2e26e44dd88c1e7b08c1c04a20240f1dfe3dbe3cbd430d8e1659fcf907]) (by decide+kernel)
def stopd6_11:=stops 48 [0x1ae40060d39f8c6d04258281a751e88b4b02201a73e16898c3296c206d340509e3f038314a71047b4d82048803c9c33327b0458dc3295053714e34672091533326b5cbf63d030a3f1cb03db9823d823f6186a608f65b056b4088034cfa74008533e33187d940a4d2fa40b28664f96c52697d2091418a7cb6c0d2be90605d4fdd,0x339c9467a0a561068a2d050aad40066d882680a5149c2d04c834547680156e1b6819a6630039ac64bdb40f7688]
set_option maxHeartbeats 0 in
theorem stopl6_11:stopL6 stopd6_11:=stopg6 (stoph 47 1571 [0x316da8b1c97e0290e014808c7bf24c318900a41a04c03157e9ff87234d014837d42e82210861c8d9ab108dbc241e61]) (by decide+kernel)
def stopd6_12:=stops 48 [0x5a73f9e037de16782053c04cb4072bc34f0e3c6019e622a170136e022c526040031f9c8d1413283d05ab821c34e3a18535c9404ca8f440295cb4402a7ac16b41100c7e00d170a72d39040031fcc468a09950f503a6400679894055ac3a3430c28fe6225f60a554f7f380df72d081b80a1735068b881c0c5b908ee413400193b1,0x1e6b853b7020ae6a14e210265c215]
set_option maxHeartbeats 0 in
theorem stopl6_12:stopL6 stopd6_12:=stopg6 (stoph 51 1578 [0x209e8eff3f1dfec405232994c4822f329926b45045e12649e3e5a20f59ffd00a42fc639f8c1890e39f8d2251e1f587d471e1f59c80a42ff0ba]) (by decide+kernel)
def stopd6_13:=stops 48 [0xe127af9d3029818f43d1029c04c8667225f414aa3dfcc06fb2d34c050abd68198e48ba2982a1b0a82a7a26b71d0c88073519b8a60a7ea7a08769d001bd73514b8a6043aa7a30039ac633d1348a69d0453d60236c0f0a9e9814e3a18f63d132b8239701e629c02641a2e1826e0cc5a140f77080132e10aee0b5452c0800f34fb9,0xfb518cf44d2294e8229ea023681]
set_option maxHeartbeats 0 in
theorem stopl6_13:stopL6 stopd6_13:=stopg6 (stoph 55 1542 [0x3210322032198f6f18a31f00f689db93758fb550c840c820c8001100b4c63f063e063d03e383123ffc704140ebf4369ffe38c76638c5c0c720b163190318918c705dd48fd0c6a638c680c600c660c5e0c78107]) (by decide+kernel)
def stopd6_14:=stops 48 [0x194edf1e08755efa70431811b25ef8f30a2044f62f047b013aa7620334ad8356900da0fce6309f821dc3c37ad0218e4e11b32f30d1e40472e2b4008f70d9007bb8ac532e099dc047b809d599fe780df7859e087871e300cf23045807158828c87e878177200032798950d0a828f44d6c74322299a94fd1ebe7410e2940843abd,0x40219a66816e400b5dcc4326]
set_option maxHeartbeats 0 in
theorem stopl6_14:stopL6 stopd6_14:=stopg6 (stoph 48 1499 [0x37f8e3280329832918e3288326803e18e32803278327032602c38c9a638c980c9645f4314032498e2c627064631c6450630064a06061e4adf80a40c920c90263238323032289a6bfdf93ffc7]) (by decide+kernel)
def stopd6_15:=stops 48 [0x4d9c733151b03ca5760811600d2719a1753f135a3e1914dc4d28fa16c9f89ad8f86459b89a58f8cc5853b63bfce039433998a87128ed00765a361b900e661170cc7650630f84254ec40658d8c6972826571b42cb1d8b55c6c4b6d725020ae1b0849ccc43a0c69d260813600f93653102d4f81f18e4e0f735582100014a197a3,0x1f0402dda0c00e67183280b74bb0408370236a66fc9986b30c0817188869b]
set_option maxHeartbeats 0 in
theorem stopl6_15:stopL6 stopd6_15:=stopg6 (stoph 40 1620 [0xe291229a0942947b880a41a48c534ca26d29924a34934a4494b9278f8f9f563e3e7d49cf48702a84c91a491a632]) (by decide+kernel)
def stopd6_16:=stops 48 [0xb043b4da00deb99a1a5886761535408492c2008da854b63b30d3680102e7286563b2a4a18da72300399c64cc151d88616217d8ec16ae08061b8d8e158ec18669c360b570438203706f2d0244d3999515820363b1010568d8c00d670a328ec20a69c6c68ec0feb1dea0b3b8e410ee262970ce1114c123b9986256c41008c193b3,0x205939c93b5854f63b38d03a583998c0d886b63]
set_option maxHeartbeats 0 in
theorem stopl6_16:stopL6 stopd6_16:=stopg6 (stoph 32 1592 [0x65d06601724d8cbe0cbc2632e96350cb801760154071968196c19684c0bb25c0f32c6a196419640e324831d9bf192018e8014801482]) (by decide+kernel)
def stopd6_17:=stops 48 [0xad00062b9982f54dfb3813318e35053b830196e014ee0c06bb80a5b42017ae014ed05a4638053b83293410001b27e330e4b01aea8ca0b4831587631c5c4c2e0f6dc2a8b81b700e36217518062b07c6007338c0d1610e6c76204cae36871621bd9d8ccd41801acc27f194436b1d88162ac043b4d820deb99846d8ec11800c939b,0x3a1eeb3d11d8066e62743f0b2b81997048]
set_option maxHeartbeats 0 in
theorem stopl6_17:stopL6 stopd6_17:=stopg6 (stoph 62 1630 [0x472f9119bc36919c8d88cd40ce21c48ce0078cd446334033791f4466e238c66c1623368335833503368d119b00f8e319a419ac19a819a497f8878cd01d49049e4cb8cce0ccc0cca079149f48cc801100cc60cc60cc44b954820a0cc20cc2279]) (by decide+kernel)
def stopd6_18:=stops 48 [0xc798a1fda142217009971a028d672300359828c28f80804ca829b63b10e14055b8d8b2582c763b050b999068e2b7e0818f318ce0425a7222d3a64a069dc023dc04eb4e445a744034eb2918016cc1042e31f01062550ca6c76205fae3687d621ed8ec406eda5687970ca2e21ddc2aa8071b2a9a810e87563e55317e0852fa0fbd,0xd1ec4142d39052bc2029e5209970156d1c39072ba0519]
set_option maxHeartbeats 0 in
theorem stopl6_18:stopL6 stopd6_18:=stopg6 (stoph 56 1582 [0x1180d0a0d08071a0c0e34103408340033f86c08c03873719f819f019f419ece3a838cf80cf6594870230b490e33d033c833c00f698c50cf2266c67813df8cec0cea03da0cee63140d8033b898cec261c6751319d019ccc72]) (by decide+kernel)
def stopd6_19:=stops 48 [0x4e2e7e70692e088dc06fb82a5701ca09970885705f2d72fd8bdb9043c37988d14132d1106d3905abc10f0a0a74c82ac132e1102e3920343147f14b405ab8f8d04bee3d0a55c164b82c7739fce037dca443869ce4206e622217397ec4142e14739052b8fd49068b04bee0a55c164b82c771cfe780df754b4081ba040a100293b1,0xb570]
set_option maxHeartbeats 0 in
theorem stopl6_19:stopL6 stopd6_19:=stopg6 (stoph 101 1670 [0x41c8de40a50de43ab49b20e1d625f1ab7696a43964d926bf6895714653e9271c8c7229524112e9f0922887b8bc4d93c57f9989eb5d53ac824a625d1395fe43f44105083820a672046192aa86311dd6b30f512ff39d792a2b1257e4f124dff870230c944e20300b1023004142]) (by decide+kernel)
def stopd6_20:=stops 48 [0x28a5420132e0536e7226914e32ec53d71c9c34eb10408370236c0f0a9cbf3260534ec0831e28fc0d14132c053ee0b0dc725016af19084b4e443a1469d3250132e1c88052bca4402e0a65c133b808f7013ab39fcf01bef0b3c10f0e3c6029b520882c2ce0870e38c1c441b88857182ee097dc17cb8c153b97ec41320050f0d3b9,0x233406]
set_option maxHeartbeats 0 in
theorem stopl6_20:stopL6 stopd6_20:=stopg6 (stoph 91 1666 [0xa260300360135349d117436583650364835f939235d006f95bd263640d150d0c0d7c4f4d27435c0046011780f580ae83638363098d8a27b656d94348034780301b650d1c0d880d860d1a0d840d820d800d7e0d7c0d1c0d7a0d78014a0d76073635d149d0d72071ae01adc0f49d0d6c0733280a50d8d6a0d6807271ab50edbd07,0x12923680fd3b650d9e0d9c0d9a0d98045e2635d9b550d5a337559d03d]) (by decide+kernel)
def stopd6_21:=stops 48 [0x23dc04eb8e7f3c06fbc2cf0410794878dcd4b3938f186875482683f6e3904d341fca43f64187608f7013ad39101777549022fb8cc2fee6245d14d3b022a1b8fc0b55855714e3b1505ce44d6e3219100e62ec33714e3d14fdce5f99043b9c86f5cc452ee091c538dc21d70336e075dc722014ef1f821ec460069e81088c293b9,0x4cee]
set_option maxHeartbeats 0 in
theorem stopl6_21:stopL6 stopd6_21:=stopg6 (stoph 91 1745 [0x158491b1511b092cd6491b2cd68b205b053d231c816c1b23de83857413480c0274ae49954c92f0d077090f68d28481ae294aa4c5541cb249fa5692e95897693092868b2993c522d107b4b89049149549254030049d444ca70ba56931e9c27271246896ad530e4030031268964f794a12625354e53]) (by decide+kernel)
def stopd6_22:=stops 48 [0x53b80bd00e6718aec13a08f54d8205eb8cc16ae099ff2cadf8b043b87f372b0deb919955c0cdb81d7715823dd162014ef1f821e8c6006919a200c565588047b46c6006b3211947608f34d1b0b3b8e4d3cd471e4608365582601e33f91846d8adf8b30b022044f3f15899d2ef17e6440372e2b2808f68d842595608414200178b,0x307d8c1d63b2acb8887047b82055973960db1832a7610972b0]
set_option maxHeartbeats 0 in
theorem stopl6_22:stopL6 stopd6_22:=stopg6 (stoph 60 1769 [0x7fe1d7f1450448aa22a8225b12aeba2c13f1209629ca61101f0248fc351127a89fa01f0f8964e5727ba4224ed145444e50448dea372909a37e97feed0c5329eb22b539c949531549f669327e8dca2]) (by decide+kernel)
def stopd6_23:=stops 48 [0x869778816ae010765c6d85ec7608caed665185aa3b7b0c052ba8c430adc0425c5620a0294fe0b444b598805a6ca0b5d67217f706006b3051815a7c09fe0b561852c613b184ac760b57043419334e1b05ab8202a2e1fdd2e41100bf9f8cc5320b561846c761b914cb95b0852ec118a5acc4ce29961d90314a6cc10005a823d39b,0x7bee8b100a778fc10f26300388cd08062ac3670d3a4c1020dc6c236c766166c1140409f8e45]
set_option maxHeartbeats 0 in
theorem stopl6_23:stopL6 stopd6_23:=stopg6 (stoph 53 1782 [0xb102a8cb44da40fe0f2a446b2f1244d045324c80aa1302a84ca46a18939480f8126111894547128fdb49158907286b29965308bc2089cd41c2873a3d12]) (by decide+kernel)
def stopd6_24:=stops 48 [0x63bfce037dc38e3072b449b889108bb8fce037dc38e300cab8c3b60ce58e43b229f71b3eab1d8a7dc285016b304c396053e9762c305ab46c1140bf9f84c53ea7653f02d4fc36c376223d8ec10ed365037ae66c35630cd8ec212461715a235ae4a02f59660813a3df3f15b0c58ed116e6655b7390cdb81d734d8210500042578b,0x10ee361bd058b5982620b011b63b30d36081020b13f1c94c7f307d7630fd8c3d]
set_option maxHeartbeats 0 in
theorem stopl6_24:stopL6 stopd6_24:=stopg6 (stoph 51 1799 [0x8a4462b10e512ea9a2712ee9e25e5072e683a0741c3e72bfdfc45a21f2f10eb1c87208bc1896721f26ebf089e945113d6a0a4aca08e53]) (by decide+kernel)
def stopd6_25:=stops 48 [0x81fd68c0315a6c108f54e42feccd0bacec4d6c6c322ccd8aac0cd99d8c00d678a328c53502628b1d89a58da16d8ec1140711f8cc3b3f98627a9d8869b0419565c8767138d86e416ac31358c4b53b199b59820a8b2e4373f9c5608666e01ca0f3c47c830035987fe328c496311d8ec41125c6d88ac621a9d883ab0444701a13b9,0x80bab2e410c0639f8cc78e97620396c810cc87e33103c561d820dacc6389885dc112b]
set_option maxHeartbeats 0 in
theorem stopl6_25:stopL6 stopd6_25:=stopg6 (stoph 64 1818 [0x39734112089145125d265cc1acda49394da4cbf44bda22f68f24224e1245e5584e4fa506a28857462d406b8498441ed0316130c602a901800f94128baa0e114168828701050223107b40c5824c3926bf]) (by decide+kernel)
def stopd6_26:=stops 48 [0xf6810e87571b2a9b18bac76c5b6b314be87024744ab83dd672f423b0cdb99989d8ec408edacc1316580eb866d476206eee0cb6e1965c05eb99bf63d9ccc266e6233f70336e075dc6661e27d9d08099bac463823b39cb15d8ec2cae029dc1919a029dc1801cce30895876205fee3904e8c540014ed660813a0c53e02000cd4fbb,0x30cd38d880c331d826d87fd7673544b8c51b954dc62fb888]
set_option maxHeartbeats 0 in
theorem stopl6_26:stopL6 stopd6_26:=stopg6 (stoph 83 1649 [0x838f83838379839d036c036b83980396010001000382971788dac0e720e4e0e4c0e080dfe0de214473907380737267a6f286d6073607350200070306f0073407330200267a1cc81cc81cc408001b4c688da40e600e040dde3446d1038e5a0df66c343978397039581c72f072e131bb81cb41c041ca81b400e3960f11cac1ca82,0x349050808001c6419d01cf41cf019cc1cec0f62d58b434f]) (by decide+kernel)
def stopd6_27:=stops 48 [0x681318410e7e1b0eb866d87631605d9ce478ea103c551d8c041b8cc4c6e080cc38d898ccec606702016ea81020dc6c2366766166c136181027e390f2b01160b761d8a8cd386c11615169c9945c2aa8669b043a26587c1b219805b835d8763db7036e1966cc33e084c687e11b33b30d3618102c8fc720b74ca052d40870a18fbb,0x89b56a0a8b0347607f42ce902519742cec344bd040cf0b39f9c9974b5318d0fc7c2c0c3957527a899]
set_option maxHeartbeats 0 in
theorem stopl6_27:stopL6 stopd6_27:=stopg6 (stoph 24 1624 [0x7852be1a68a83c79d57c3410012e1197050818cbcba72f2e52f2e987]) (by decide+kernel)
def stopd6_28:=stops 48 [0x5ec6b27e23f53ef0ac6c0b2d83e3091a409450753d055848dc74a0a97a0819e1233f3928393f055a9f788a150492a041551399f1eb1a42fde5e0919f9ab19d1f95854f8bb513ea3d0aab93848dc139bc6b504155607c5e11b27ef9730a7de02059eb1951f8544abecf4fba8fc186a1810563e89d47f081b2a7630db82d548fbb,0xa6612363d043a9f781bd66ec6f4636a3f0eca9f788a563d16589258bd146af5e023d27c105547c67c]
set_option maxHeartbeats 0 in
theorem stopl6_28:stopL6 stopd6_28:=stopg6 (stoph 66 1854 [0xcfb83e7e5c384701a0e1221194be7e5c232e51767c8a211c946d0708b9f41cb528c31e3584723a371466c62046056f2f9f02a8972b79702a802209738e9c7252672d46118c3ca3]) (by decide+kernel)
def stopd6_29:=stops 48 [0xb0332c7df067671d120b0296c7df2e0bd50206cb18f28048a951863ba1f63aa3f06883658ec4ca318f9f8d1f8c66f481e6ced8e68c7147e195503cc2a2c199586631490250264530d12f41033c51f9c82641e687e2c51893e08c8e1233e3d3308bf32f859d5e823f0a02364fcc29f07482058f4606c1979f7c5f82299a29cf9f,0x318bd204fb1f456a3f18ccd156ced8f6c68ce466e5370ed]
set_option maxHeartbeats 0 in
theorem stopl6_29:stopL6 stopd6_29:=stopg6 (stoph 44 1628 [0x18f1c78f8ebf8c72706680088072625c667066625c7472de5c6660088066507460b3e58e3a301f1a6e876b3ed5d07d0ea30e499672e]) (by decide+kernel)
def stopd6_30:=stops 48 [0xc56e24106bb014b065b1d82f414ecdc9ea8fc2d21c96764f34643a22d511668ffb33d7d982f6931e52231a9d829d8315b820b48364f8ec610f1e92062521e2a3f1a5a7ac8547ec8363e19563a314b84de930f8c6668b1632059d82658d19c8c0a0b37458a0fc4766cadc1948fc2ec7f515958fac3e30db876d4f82457827cf9d,0x831d8fc3a1c9609d581995760cbecc7a0a760]
set_option maxHeartbeats 0 in
theorem stopl6_30:stopL6 stopd6_30:=stopg6 (stoph 39 1832 [0x7320bfa1d341d281d341d280e3a605dd0e9817949b83c74b0beac7543c7490bea1d208f1c74a0748131d241d20f5e8bfff1c3e3e3afe3c7]) (by decide+kernel)
def stopd6_31:=stops 48 [0xdc32233b7353188a539649b1922c7df08cbd9c7591ec3f4b191aa047e760f1d008ad2a0438f1507c8cac043f667ac8b47e23becc3d1f2b4d883108724fc561db053b1b8c27bb1e85943329021228314f8ec66a2fc605d580b2b0332c122b018bd9204cecde8f24621f8664c082660c53e3d18c8947ed8ace6ddf6608609d4fb7,0x93400ab009c364ef2de415ac126d00064e198cb4b9c80f9d1bf13198214e63886]
set_option maxHeartbeats 0 in
theorem stopl6_31:stopL6 stopd6_31:=stopg6 (stoph 42 1870 [0x94d2554bf01484aeb53ad4e8b1f1cb1cdcacf9bb4e2c94e5cdea089cd4475d1bd59f0881101bf47050c63cf8322174811018483226417223c7]) (by decide+kernel)
def stopd6_32:=stops 48 [0x84cdb3832d949718c68e2615180dbb25ee50c0ccc66342cf204f15bca161f436208f55b05b9b19800e431051a9624320003270cc2cac062b73099af518d5c4c2a301b765b1819b982dcbd8fa58667149e20043aa460ca02dcdccc0a7530c7800c7c7318296b9414da2f8c052ab39814b3c8063d1bc60066f185f824c003dcfbb,0xc000649f39b76c16e9140649a3f298e1c32b982dc00294f8c608f68e16560315b1]
set_option maxHeartbeats 0 in
theorem stopl6_32:stopL6 stopd6_32:=stopg6 (stoph 106 1583 [0xf7752286561577522865509ba1950347530d163a98b450ca6733090cd3575a1948e610c2328803391874f77186dbb4ea86500d386864f0218599c543270ce1c68eced9a72d0c9a1831930f7192c3518a191c3523a19146618c885fc643021190808c8204640063e2fe31e93f9f8c720c70046370048099fbea4cc9df104bdca3,23]) (by decide+kernel)
def stopd6_33:=stops 48 [0x5e8315733f28031469a8f60bdc8dcd16e9ec2a60d753becd5c296c05eb01b2b4c0119d6d980baa5d6c1e111eb0f4302081647e3930b4dfe20e9040b0a068e6181400813f39334a730618c65331982458cc6353c810565b180865016e00ad67ce63010c8f6604c6c530c0860409f8c462d304de455b1801b9c64f66000324fd3,0x19ad99bfc42eabcc615b59c42cbd95cc4da015b8c10ca7727aa13cd034d30c003053e017ab98d36327b]
set_option maxHeartbeats 0 in
theorem stopl6_33:stopL6 stopd6_33:=stopg6 (stoph 104 1623 [0xe86703987dc23379ac633701769dd0cda069ed0cd82b141f72ca866b0c8ae7336866a3984cea19a4e610cd8a0ebedb19a0b66ab54333806f86f3a654333006f89a50cca1a06f870573f70c302201d541d503570a1978037c0d96a1d5065a865d0048008c030d9d50a2661a4f456c048036663d101be5b3507a261e83f61e6cc3,0x39d77a1d58e615d]) (by decide+kernel)
def stopd6_34:=stops 48 [0x7db06005e6d2323d8b2582c7081b0d0fdac0b2582c757331ab998de5c057b78828414aec64ef66b081ac41a0284fcc62fb57331ab9982bc53b8863d5cc14ae100508a3f318b2582c7676ec0a16b304990687e2b055828583f5ab9f65f11969b4ca0f9d96c70eaf232d371901f3b3591a5998bf5698c6c660376a9630013dcff3,0x24c536a76fd3180191916c6007538c294b621a049940559f86cfde2941]
set_option maxHeartbeats 0 in
theorem stopl6_34:stopL6 stopd6_34:=stopg6 (stoph 88 1650 [0x91a19f036fecbd0cf61a11aac646875c06aa197a1d6c1d701d6c1aa4f7cc21b6351811a781a741a701a6cb634d06c694075a075a0759069406920691068c03f091a2c1a245ea875806870acaf63439efd8d0c331a10f63418dd50eae0eb00eae4b820a01180eae2fcd8cf40cf27867803ce68d0cec079ce4a19d40f387e973f7,0x3d14dfd]) (by decide+kernel)
def stopd6_35:=stops 48 [0x47b013ace620815ccfd8ca169e447ec9560ae2d4c8d63198cade299c443aa27eab9f67026629dc49f6a18f993e4023d859580a760c8cc031414ec731801d4c42ea300c54ad8c14da650536c5b180a5147e6310eb358c14ec629b66b3029b2c8063d5adf040c7338cc084b1d8828e3608f602758ec4105958c00d660938c28fbb,0x23d809d4bb1218865590050b58c60fa1cd224320d0fc562d94f90bb90187e630]
set_option maxHeartbeats 0 in
theorem stopl6_35:stopL6 stopd6_35:=stopg6 (stoph 87 1883 [0x221eaaca0892fc21e720d67a21e83664ffc33f21e888af606f851e641081be1155ee1091741919446d048ea091f412428224ad01be7bf3081be112b5ce125a8326680fe063e91e89aaf7cc24ed064f500f81479c25057b8650d063128e53207b4f720c582]) (by decide+kernel)
def stopd6_36:=stops 48 [0x20a1f837d9d8ca0c0529fa1b27d193a9ec32674c6005e61518c8f6c9b676c99047a80bd00bcc5b3191ed92e09d63b05eb5316c823d56cfeaac608f743ece04cc03918c089b4332398c2a62081f8ac6353c808f4ad8c680078dd0c42ea300c54a5942030fc861e7047b2d82f743399fc59ac63b198d0d96409e29d600a17a0ff9,0x2a651a6c4329d8b6181280813f1c82759cc4141f49f94d94aa1c399a57980651a03cf193db2853c82752ec7d6]
set_option maxHeartbeats 0 in
theorem stopl6_36:stopL6 stopd6_36:=stopg6 (stoph 99 1759 [0x756686fe0de75aa86fb06f93d846f8030652f540320bed0dea3034c250de80ea63e5437906813e0ece0de27380f80ed61823b503b4818de0317437781e603e03b403b41cdf2a1bb8355c7660d79a86ed076703359ba1bb06619a3b30cfd0dd673f366d050dd4730d99ad550dd20dce6a11b8c0c6e20d01f01d94e7097b86197b,0x1db0e7ce1f3f38dfe7be]) (by decide+kernel)
def stopd6_37:=stops 48 [0x46d406ef91b9b2c5195ebd8d2d3c8c6662255054c13ac760a760c180b39bb18ecd0c10baa998002ff3e03fa0c545b7ec85d56d980e5b29878447ac03020810589f8e4c34b656abb08bb2ad9ccc0655ad9fed3d840d4339281b733fca35b2a4a156cfa7262b607f58ecd14099b41000c567c86466018a0a74811338a0c01913d3,0x60016c9f0377062ae67fd00628b651ec14ece2509101753f1c91bdb98a9c62b36c00aeaa18]
set_option maxHeartbeats 0 in
theorem stopl6_37:stopL6 stopd6_37:=stopg6 (stoph 103 1900 [0x9c282ef2054548641a8c9e61916821ddc39b4fff87dd6331e76c351949037c20e5279fbd44d94aa5a48279e627dc0df39e56a9a9e61859d294406f949d4e4fb81be0646921f9e5cab09661dc4fb81be6b7521e3487913ced756649a1b795a126b335bead29d4903f8c87a53cf9b815a9210b875ad2ee07f05ce1]) (by decide+kernel)
def stopd6_38:=stops 48 [0x9cd3eb2d53b855517ad9cffef13b855517a8de60246aae181780813e3dd40d94e616748bb1f46969e44c638960c32cd8b618104d8204fa72303286120b740c062339f2d898c71285f0c086040b24e1c82f7b2b9bd09b7b3998f04031b0865b9a2e4628ccc765a989b402d988182193e06ef1901801798bfe327b7830018b4ff3,0x2314546adb8155317a37b2e5e158cf8f447eafa304be95dc246aba535055bc3e1f2828b2d1bc156f019e7d6d0023f89cd186beb2dcfe8c1045f8]
set_option maxHeartbeats 0 in
theorem stopl6_38:stopL6 stopd6_38:=stopg6 (stoph 72 1837 [0x1de30d95a1d1467971d10f767d4742351d04b061e04603a016037c1cfc092c0fb61970dfca1cf8d4389a80df3dc2ce5ea0c73935e71db81dac1d840800f71dc41da81cd821dc81db41da420865cc99bd959f70905f1a277e61]) (by decide+kernel)
def stopd6_39:=stops 27 [0xc461eca12cf597e302ea7cba8cbec9f4332426d062a7e8051fc26617544658fa14b3cc4825794f61c9205e912d734018118c8969ec17ab98d341b2844b1ec54e0d947e311929cc2a634b43db83060a7cae2197a97c6231d2bb2ef723d9805e93ecf8ae1810748204fbd]
set_option maxHeartbeats 0 in
theorem stopl6_39:stopL6 stopd6_39:=stopg6 (stoph 57 1876 [0xcd52479a634181100eac730fbcfc6d10c3f3714f1e61f5bfa88b9d531e7bf86e85547986dd9d6ab8f3bf86ec533766b23cefe1879f981be6c424b03ed8432]) (by decide+kernel)
def stop_d_6:=(((((stopd6_0++stopd6_1)++(stopd6_2++(stopd6_3++stopd6_4)))++((stopd6_5++stopd6_6)++(stopd6_7++(stopd6_8++stopd6_9))))++(((stopd6_10++stopd6_11)++(stopd6_12++(stopd6_13++stopd6_14)))++((stopd6_15++stopd6_16)++(stopd6_17++(stopd6_18++stopd6_19)))))++((((stopd6_20++stopd6_21)++(stopd6_22++(stopd6_23++stopd6_24)))++((stopd6_25++stopd6_26)++(stopd6_27++(stopd6_28++stopd6_29))))++(((stopd6_30++stopd6_31)++(stopd6_32++(stopd6_33++stopd6_34)))++((stopd6_35++stopd6_36)++(stopd6_37++(stopd6_38++stopd6_39))))))
theorem stop_l_6:stopL6 stop_d_6:=(LA (LA (LA (LA (LA stopl6_0 stopl6_1) (LA stopl6_2 (LA stopl6_3 stopl6_4))) (LA (LA stopl6_5 stopl6_6) (LA stopl6_7 (LA stopl6_8 stopl6_9)))) (LA (LA (LA stopl6_10 stopl6_11) (LA stopl6_12 (LA stopl6_13 stopl6_14))) (LA (LA stopl6_15 stopl6_16) (LA stopl6_17 (LA stopl6_18 stopl6_19))))) (LA (LA (LA (LA stopl6_20 stopl6_21) (LA stopl6_22 (LA stopl6_23 stopl6_24))) (LA (LA stopl6_25 stopl6_26) (LA stopl6_27 (LA stopl6_28 stopl6_29)))) (LA (LA (LA stopl6_30 stopl6_31) (LA stopl6_32 (LA stopl6_33 stopl6_34))) (LA (LA stopl6_35 stopl6_36) (LA stopl6_37 (LA stopl6_38 stopl6_39))))))
def stop_x_6:=toC256 stop_d_6
abbrev stopL7:=LevelN true stop_T 7
theorem stopg7 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 6 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_6 Wp hs=true):stopL7 Wp:=levelStep_fast (nx:=stop_x_6) hs stop_cfg stop_l_6 rfl h
def stopd7_0:=stops 48 [0x803e3b06a887d3f66187f11482227ded0123f984be598ff310decd30e3183737d98200cec3f21115cd98208d34468a7b46784457980336a7b388c16f0e9a005ec123f001116e6197b06a8aa53f4668fe30216bb994c7f08ea7e615f05797d1010b6f64694ec5fa193d964101bb5bc43e3f9c4607786ec32069eb93d87a4222f3,0x8d52007d887c5f820f5]
set_option maxHeartbeats 0 in
theorem stopl7_0:stopL7 stopd7_0:=stopg7 (stoph 97 1487 [0x6a69061f668790138575a7ec04e2fe116651a766690432666f3f959791baf5f069eb0e6b3e735987666fceecc3d3c2360e3e71fbcd6bd846204413f0c9e1fbf3012828bb80940b674f71a41f86218c0ab23a720b30138bf933]) (by decide+kernel)
def stopd7_1:=stops 48 [0x32c7f1f7a7b101216b63ed2f61210c68f96c7de9ec41824200d1f2d8fbd1f88090b1f1f693f3467c1048401f1d8fbd1f88090b1f1f68bf06a8484d1f1f6648fe09f2be20616ded1b6193b6638fe8d90c9ec42fe692e21c4e47b8cf432f6fdca1a01eb188cc51fd01a9f859d015e7e887ce2770f5827d2ff23dc43e190011aefb,0xcd147e0d530b8f87d1ba193b6678fe12118af98dc33343]
set_option maxHeartbeats 0 in
theorem stopl7_1:stopL7 stopd7_1:=stopg7 (stoph 121 1496 [0x1b9ff6102200e8f638f9d9074918e9f6289474f0e3b1b7657f0864025069b47349d9bca9148c4385d9b24c238e2c06d0d93ea46d336a9aefc1166d3fb089b7797dfe9e6c04a19d987e09b34371bf06320f9df9fd62b0c436719bef66ea110c8d660271ec30c59bed9b3]) (by decide+kernel)
def stopd7_2:=stops 48 [0x3c8c337d2fbc100b757b30b831f2d8d7cbd8c00bcd746419c53d84759d986b60af5cde51c6011ec10ec7c633f09ba81027d8f846d1fbe7cc25f8210017273b66e8fe5fd4f7819cc1125c7d72011c2bdb36c3364335c7f1beae408466a90dd1a33790dd3dbc10319fa37d1f041a7e09f43e19420029db34d88df303557027cf9f,0x19c67f67083f130b036eb9ada0]
set_option maxHeartbeats 0 in
theorem stopl7_2:stopL7 stopd7_2:=stopg7 (stoph 107 1505 [0x3da4549134367b7676d69636661f553a78f3086ec0883dc2cc0883a2ceffed9c2fa54c45c8a381fc1049babb0ceeaa89a6936c2177efd9a6d2ec3773ff6ecb3e2c453297e31bb26e527cfe721e0440996ae0fca641da3ec04e35bb9fafc22ec2ee320fb673f9f9b]) (by decide+kernel)
def stopd7_3:=stops 48 [0x37af6cf90cf70cf51fcc37d1ce10227f6798be303f2bbb3c47f7d7301f95dd9de17c64a6e637d44a8cc2bda3d8894e09556d9412bb008f602755ec44a76b472afb2025766b1050f633b519d688e54674804f637d42bda3f287a9dca0028fc72384aa97a0a5033cf9cb39c3f829d830196a085c0d93ef6ce51fc6be690206cadf,0x15741c5a604ee08933d0f49e60a33]
set_option maxHeartbeats 0 in
theorem stopl7_3:stopL7 stopd7_3:=stopg7 (stoph 85 1518 [0xd8603081c30edc3a7a70887e983b787ed38728c4e2a8728f9236c21c82184bd286da71f84be6c2120c25e0fd090610e6db29a1fa6e9e9fd0d3d69bbd861b05dbbbbbf861]) (by decide+kernel)
def stopd7_4:=stops 48 [0x9e83b504deb7858cbd8207582ccf8f477a0a35dda061a023f8c051aeecff08131fde08a4dec23a9f98408238a6f828ce2e73398885071182dfb93d828ce36711090aad1d29bd9fa9fb3ed5f05797d10bec14671b995f508e2822141559080057b10cfc28ec072b0e3392b7051a1fd857d4238a3c051888582ab17e0814600fbb,0x8033b0b5a6f0449]
set_option maxHeartbeats 0 in
theorem stopl7_4:stopL7 stopd7_4:=stopg7 (stoph 114 1523 [0x2ccb96b7044638f9174ff69e2dba78f531a14910e3c70eb551b9ad54b18c37599c9d9234b18edd8a9fd77684384430e9c3d3c3c61fda720f4fe8bcc2419a19a6dbcfce6fd37e87e90720f201b47ff8e1c3ea0f5803084e99b270e2d38c06823013836e8e5d7587]) (by decide+kernel)
def stopd7_5:=stops 48 [0x88af648039c89bd5e820b1b391a7aa4f6313f078a760834fc13e8fee2086145065c8003e3b18afee4f621869850032d8861a33e082fa00f9db42c0bec7f075d25eda123f83c57b683a027cdf075ee414451d0f2d82186940eb110b7b7f3050a0a03ad8d054f60a563fac803ac01f3d944507968fff301beabc1d669408142bf]
set_option maxHeartbeats 0 in
theorem stopl7_5:stopL7 stopd7_5:=stopg7 (stoph 152 1533 [0xb0a38c1206618200aa4bd0c0c0734da727e8605038c0e0c0c63938c460606050dd3c316b955b180c5ca8601230dd61810b71d3ed8f8b174ff63f68455ea3431ffadcd0c0606155b9a18fbdb6ddbedb0861fde71808041428fa04601fbe70c3cfe86dc7fd0d5e118080e3fe9254710fe90bb718042c7cfbb3ee361ee18000f297,0xc204fc0610610122b1183c7061c630796c60e060b0318341828182c1834a71830182c18284fdb63049a87b12303918]) (by decide+kernel)
def stopd7_6:=stops 48 [0xc36ea96d986f944c3f891d53089a5ec6006e6da32a60dfd3d84759d986b60af54de4cea4f651b6c40295dac402c047b013acf659c104001f5ac10ea98f91350319fd254cec6fe8fc26ec7c282c078aa67651547e17b54ced1da8fc13ec7f72a576091d6808d93f7cf9854c33a89f887313851c20d760ad39c8b4dbde000a8ff3,0x68886879fda1a0f]
set_option maxHeartbeats 0 in
theorem stopl7_6:stopL7 stopd7_6:=stopg7 (stoph 171 1532 [0x86dfbf3081300c1800c86b6c098060b352f87dc61f0301f0182818782f8461d061c03c58a30a1aa71cd543038f1888c360c34014a0b98a7111848c718640effc0a50387bb68d814a4603091938c2a67e5c618010e061703c08813043818580f18540f971850184c4ecda184817f818180e3088052830281c0a5083814a7b873f,0x1e3871d3fd97b430c16e9c35ad73a7ad686170088034f5ad0c2c011073707dc61f2df69ddba1850183c03f81824b6184f1a184cd46081a21b76c073060e398576a1880e630f0aaed43091e0fbf68f4fe8619ffba7f430c07a060d0620036fdf9]) (by decide+kernel)
def stopd7_7:=stops 48 [0xf817368fa7b0928a6f3813b863e61250028f9f7819dd1f8c3d62060e357768e870423cd1a361a323f986fa3c47f1a78647b180b95e6017b0434f4fda2e1fc10c3471f3d40c8fe19002f6087e28fde08181e93eee8170fe21b982001e93e668ef1fc411ad6f40a8fef04036551f7b68a8fe44d3485fb94951f6d8828aabed137f,0x1497f3012553da423f8497527747aa7b092832431f7947a8f]
set_option maxHeartbeats 0 in
theorem stopl7_7:stopL7 stopd7_7:=stopg7 (stoph 79 1569 [0xb2be8c367023467f6366cc23e90611d60311e84408d1d97838c3761876eeede9e9c62ec6210886410ec110c829af556c35ea9a319674f1a73a9509761dbbfa94878e1c76ec11b7eda54f]) (by decide+kernel)
def stopd7_8:=stops 48 [0x162c28c056b0833b14cb4ce4433f33eb0cf6c64c40c4cc84cec32b30063b602c50a202b51d1067e29968029e8c603cd9a8adf800587e3304db5b045b7b002775e6189eec8e6013f6928fed230c8f628fc87b40063e73e067947e3135277346001bf5e6189eec71e010fc6367065a84525de12518f7]
set_option maxHeartbeats 0 in
theorem stopl7_8:stopL7 stopd7_8:=stopg7 (stoph 99 1574 [0x47257586512e7e778eb0cb21ac4a32e79c8dce21ebd68eed520c9e30ddbb67672761861118bbcf93badc9c5ba3171bb28dd967e9e3d6aeb0e3cfc61ebcfa872f375ebe737cf1861ebcfed7ac838c38e3b063]) (by decide+kernel)
def stopd7_9:=stops 48 [0x34e6a6f320c1ac621de4d38c1dc4800147ef3193f84759b986ae0af6ea0e9602459a981019c04d8067310518be41dcc539680063f388c66f499f83cd9a92dc1000c7e66581588108991a4e57f4eef040c63c114980834079a03dd1e2035d018680914d48fc430116a0c999d822c9f88618ecdc0007fcfbb]
set_option maxHeartbeats 0 in
theorem stopl7_9:stopL7 stopd7_9:=stopg7 (stoph 116 1580 [0x19040c64003288433631f831f1ce1d4463d008c03489a31e00398b1b6176cfe86ce69787ce0610d10ddf9c63c00480318ec18e818e8e777f2507817a3c622adc79fc180a41bc318e48c638154dd8e31b98e31b00290ff18d470631a11bb8c38d5706ce4e8f1aae0ddc64ecf4ed10d570631a831a03198418c621643e75414603,0x643031908e7]) (by decide+kernel)
def stopd7_10:=stops 48 [0x78ceaf86a2c7ac98808a2cfa35167a32b53ee41058c71f0f7b30266b1ba85e49dcc36b880998c3f3a832d94814eaee3162d73033f4be14b4ee1676160f533abe0818ee60b767b1009b75b151b03cacf62019218fde416e9fc4026d97df040c7738cdec23accdfa661b982bdb8845d9ec436d9434ea608f602759ec41000b13eb,0x23e511ee87e0b30c6a63f1e8cad4202c6976084de78f87a0b3]
set_option maxHeartbeats 0 in
theorem stopl7_10:stopL7 stopd7_10:=stopg7 (stoph 95 1582 [0x4d5e61a0140d46472d2f191cd69e38c64603b7c431863229edd0c0880316eeee38c3bf80900631d8ee024018c740090060240186ee31d92f73b8c747d54180a61060298418c780c8000e615b08631f9ce321031f03229ebbce322004c0418603d05cf68c86013010404b03026020c301f02]) (by decide+kernel)
def stopd7_11:=stops 48 [0x4814f838c27aafb4f47f2c4919281201f99f1fbc1031b994651a768d39469ba7b10c69ab0b0ea04585676d3341e6a7b04499c8c067aee5191fc1ee81052f6219f834588190819ececb0e858547e4819ea7a215d822432d3e72d311fc1ee26f5bda5e1fc492c0aa82cde1f7769686958fed294f620cfeb6c2c60f74f608b02bf,0x4498e8c55e925f10c64a]
set_option maxHeartbeats 0 in
theorem stopl7_11:stopL7 stopd7_11:=stopg7 (stoph 126 1608 [0x58c6f320dcd411b46166e6d0c6d185c5191393d3d9e38d301348dd1809818d761188118c38e18ea4a18c7cc2ec7678d98bc7ef855e3ca78e9c6026098b746984482310d761188118ea1a18c7cc2ec7678d996a49c78f1ea02609a64e2dd1a60300bf7757670d5c99ebeabb367674757f05d67b7]) (by decide+kernel)
def stopd7_12:=stops 48 [0x7cfa087ea8fcc2be0814fa08733dcc1c14be0ed481a3786658245a0c6a18c5dd03a3f914ca36afb4901229a7f0a5d05dda821a7e1fc3fba95dc6337a541868147e0f3a0cdc8a688ff47faa82b7048fd47e30fa09de9203dd01ae80c327ec942274038f8f503697cb12c068b027ec28db11f6c4ca050987c316624ee838c262df,0x66e60b14287fba0768014]
set_option maxHeartbeats 0 in
theorem stopl7_12:stopL7 stopd7_12:=stopg7 (stoph 102 1617 [0x3de84638ec1fc4e09a166148bb09addc0ae6eee050463752da28d3c20815e3671abd99fa3c7011c671d3d9c5abc60f60b1b778d463b529a2996a9ba3cfe634701300180162c1f400601981062bb38c04705aacc04d15d50140013066ed5046d185c518c89c04d09c58b]) (by decide+kernel)
def stopd7_13:=stops 48 [0x301b9962d120e5ec11601b9845d3f882100fb7a4141fc8000c7d7310cfa0033b89067d04980802938f461e858b0bf7ee41405bd00fc8a1a9a7d189492f865086b671b982c5ad8a5f201935b149f4419f0414d1c7c3d00fc8a125a7d6a3903b692351401daf13f8fd47d867e41da0c94fa3f5402c5851bd8a6f2c98801da00ffb,0x6a48a3e798119030f5fd2129ec12]
set_option maxHeartbeats 0 in
theorem stopl7_13:stopL7 stopd7_13:=stopg7 (stoph 89 1621 [0x4f37ad9870db0ea8750f6ee0fcfe0d9fd0e1118fa022168c3011009a6fa5ed5d84a3ce5af5773530fa87018037366c221bb209a6866beb5ce1cd09a6f59fb04b39fb3f783ba1c7ac21c3849ff87]) (by decide+kernel)
def stopd7_14:=stops 48 [0x33f7d9800d2b372c690d1bf042ef0c7ced03e3fa44481243d0fc440ec7df5c1090d4fe61aa28be2cb605557bbc091b750aac046a786a686a58fe30f0c8f6f8206379c08cc187a022edec32b01bca42d1ec41475b0a8c06f23f74023d809d67b10ed61e35f32100e1fb1a41502ab2097b10ef271dc483bc824dce5a0080293f9,0x162c28c64c40015cd931]
set_option maxHeartbeats 0 in
theorem stopl7_14:stopL7 stopd7_14:=stopg7 (stoph 121 1625 [0x145b0a34d872651c4de76fa9234eee4ea5886ce910f2489675e759bb70f91eac1c8f41171272e1e9f30f4f6b756f5a2b6a4ec99ef2a0f67602201dd48eb0f984621c890eaf883865f343f3aa1ddc30e180d204336efce1de3410fa8708778d046269a19a1c320c219bed9866870c3b3]) (by decide+kernel)
def stopd7_15:=stops 48 [0xb2297cb1ec411b0a3ac489b0b26c1e7b0a3ec23badb0019a9963d122697cb1ac23ab0b26c1e7b0a3ec23bb1f7cd8653ef9b04018f8fe501d2599e25f2c8a18f53d826cd983323eb65911fcb1e851d4f60b16146326203b7980063ee658f1fc8ea4fcd31931031f0ca7dd8200aff304f52fbc0d2aee8217f]
set_option maxHeartbeats 0 in
theorem stopl7_15:stopL7 stopd7_15:=stopg7 (stoph 197 1635 [0xe366edc9571b166d538b449c8ddb907ac65d5020c361e04182cd92c49226c3f26ca3acb21e6f5b336116768c2ade80f62bc61431b3b99b777fecddc59a136af88d14439a717e6822ccd855e34a48873562fe51330e18d282af2db8d29621fd34d369ea12d06edd2202681e41e91974cb26d3caa1e6c3cd5d0da2758a0aa1ffae,0x1eecfd16684dbc5e1a08b336157c76a221cd67ee8e601ec189bacd9a1373178a899870c554ae1b71554c43fbee469b3709a9880a407d3799bf747300ca3316]) (by decide+kernel)
def stopd7_16:=stops 48 [0xb426297a089261c9cb5ab610661a31fbc4fe8314417a20b53d8b35056c03a76373290af63d120b340063e39bcd8c290a3f0cdd8f450fc162e14d8e0b35464e205bb01b031f59b6042cd007c7e191fac02356487f6d574def09f82c58518c9880dd87340063e336aaa209d1aa684eb4412a20a4af9645863d60f3d5988ee18fdb,0x1049c]
set_option maxHeartbeats 0 in
theorem stopl7_16:stopL7 stopd7_16:=stopg7 (stoph 162 1649 [0x50e3431712292491a14af8cf6139248cf20cf20d086c49a65dfaa1d31a0c1a081a04c8f44a24680067f32233f033c1ac67d3e25532efd319f019ec2092c9af80a40cf44c5319e0af8cf207eb19e0d767fe6fbef63650c50599b707d3633b8ce5fa2b6e97eadeabcbf45670cec7bb337ee6d9ba5440a116d9bab452f666fdcdb3,0x1023a3666c6871dedeabc4b43429677aae341905d1aab30e34090750fd5c38cfe4234ab30e184a867e0d014897d446870d886867b07eae6ebcd992867900520df4d71e867800523]) (by decide+kernel)
def stopd7_17:=stops 48 [0x13f7193881c0c5b81317133909ae5fb10019ce5f0062703fec058b1d8a12007e3c24a7c2511c0bb80605b6c056b1d8812007e3d1012f61fc0cce231d8a689042dce700066eda20df820028f97a48122afb10f284800c44f9e621e47d0c67dcf457a482e6a240110f9e4905cd092221f4334fd49200b5a08704bcfbd]
set_option maxHeartbeats 0 in
theorem stopl7_17:stopL7 stopd7_17:=stopg7 (stoph 126 1672 [0x6457fbf5f957cd2490a57f715fe65ea26135f3295fa24dc4d24b1c0870b55f994809e16391393afcc24b399497e42913c07800a80804f33971657ebf2ccb9ce456881ea51f4115f944b2bf18aff2bf16e5fa38b01d08f5e57f8e1118cbaafd3188a030994f5aff3ac23aafdc31f6918afc061080600933599a1134d18e4d]) (by decide+kernel)
def stopd7_18:=stops 48 [0x34167a91567208367a09f63a1d363ee77301e6c1c64e03dd8f144048e1f80c5840d8167b069cf4316e04c5339c835d80c3602459a98f7f380df72910e022da0c99ce411667bf9c06fb9488739081b981cc71381ff70162e1424e3e1288e05dd416db80ad70839cfe701bee5a21cf4206e603b50448003453b9]
set_option maxHeartbeats 0 in
theorem stopl7_18:stopL7 stopd7_18:=stopg7 (stoph 139 1693 [0xf1b601b5c1af81b583e95f8d9e0daa0da80da60da40da20da00d9e0d842fc6bb06ba06a8162d103d41b38013c1b341b301b2cd6365036003648364036283638363036283620bf01e01b0c9407817e36103608360035a0bf1afc1af8d635e835e035d835d0bfe88d660d640d5e10d5c10d722a35c0bfb71ab48c6b61e3111ab02,0x3c0bf5fc637383730bf1b941b908c6b725e3afcb8dc60dc44718d6c00f000f00d425bcbc62c5e38dc22fc5db8d6a5b8d684b8dc00dbe0db60daa0da80dbc0dba0db80d7c2fc6d606d306bc06c506c406db06d206d1355f810e0da00db42ff7e36c8b]) (by decide+kernel)
def stopd7_19:=stops 48 [0xedfe600337b285fc206cc0bde2062d7d802cba5f05693ac0aee480063ef321113f84bd033a980be8614de47aa1fa48206e376077540e062dc84df2ff8800cef25191052beb7024c939ee000dde20a47fc16801f1d7f02d585a2025ee3af820634f4084523f1e851ff31684dd8ebee4282cf4b2ac0d7b1f720f137a0890d04fb9,0x84b]
set_option maxHeartbeats 0 in
theorem stopl7_19:stopL7 stopd7_19:=stopg7 (stoph 96 1696 [0x2c4d1bcc68b7e3ef167310d46e21e4638ddfb1b7c6f33e2cfd1bcc209363e2c6f23d18de201ae060271ab366ee18b035c1bbc76186ed9cd0fde0dbe3781a9a1bb8fedcd1bbc4f5035c2a90ddea593ed43c71bb81bb4949c6de06b917f6e376036e9bf1bac5fc63750375037483740bf2]) (by decide+kernel)
def stopd7_20:=stops 48 [0xd2f1c010b6e68355ec2f2017723687f1801bbc61fe4b233e886ee29d66e25d60b6db982bf037514ea3f097b5bc0c9b9a45d0481eecf6830301036600c5b0103504c55813339830dbd824579920c6b3cc2c0ce64821ade47028c019b98e04bd92000c93ef25230641010bfa64848197b22ba1155342344167afe3414200110ffb,0x1105307aa9ee]
set_option maxHeartbeats 0 in
theorem stopl7_20:stopL7 stopd7_20:=stopg7 (stoph 113 1692 [0x1ae073f975035c02302091bc80dd1be00ea37a018d724637b96c6b803cd575bbb1bdc0ddea1cfc6f527f2ea06b81863788185d8fd5d9c6b735feb38d6c06eeed9fd76aece35a9e847e37b035a06fb1ff4d0d9b31bc0d431bd4771bd46761ac097d86f4358f8d5a73b0d541a35483540352961a90b0d463bd9a3510e1a841a802,0x7475f4ff58]) (by decide+kernel)
def stopd7_21:=stops 48 [0x21852231e4422bb1d11559a18d182cf6f6ff312eb7b081b30446e65974b62db081a9800373880ad40326498d13d8545bc823d809d24a6867b1049daf0005e6d884467b242796025ec0ceb021be49040dc7c24fc702851c88e1014ef2f409314e72f40ab14d1233d0f55c68d12051bbce00028ff3]
set_option maxHeartbeats 0 in
theorem stopl7_21:stopL7 stopd7_21:=stopg7 (stoph 168 1679 [0xf08e1a1870a23e384835e03860385838501fa37f038491f1aec34708070706f306ba0d8ffa6dbc268e0c7833f1c141c101c081c0c8ff3367f2b3035c1c081c04e7146fe03035c1bf41bf002301be80e5146ff039f8df60e004fc3e7346ff0d1bf8f0dfa27acd08df85bf5b367acd0ecc6fb27e1c6fa06f90d0fbe06b853f0230,0x389038891f1c241b4ce611b3c09a36601342365811b280e10413f34710070806c90381e80d900e1e0e0e0d8e041001e80d8c6b3f663628362037f806b837f9eddf9fd1c380c6c20d1c3c8fabf38d821a037038711fd6680960e180d7e1b375571c2c1af8d603a05]) (by decide+kernel)
def stopd7_22:=stops 48 [0x107e1fc90634d1f7d68a4a9fc9059dbee03df504c53d85e432e69190f62025ecb64b237914e8647608b1c0a3de0064b3c8e449063e391c0a64022c2629ef003253e85e402e6d11b53d88097b2dbe0818ee7197d92c8cf221b98a759982bf037114ea3b097b5bc00b16e65234045d7d920cab79320a0212af620936d94c000ff3,0x68218b4f61034c05dc90b3c51f3e84c413eafb5747f0bca64ee48296804884bd]
set_option maxHeartbeats 0 in
theorem stopl7_22:stopL7 stopd7_22:=stopg7 (stoph 98 1811 [0xc3b58047038fbe4b30d94a5dcddbbf4c04bb0dddff9bbaa4faa92652110965d88d443f8be49174849ea798c662f925d21e7cc9d2d886b1e896497491749a1088c43371f7c934be1d993e49a4aeb36de11d63f57e77c90e6872e8463ef53112e7]) (by decide+kernel)
def stopd7_23:=stops 48 [0x6a7dc821688e3e3d34193ddbe168a7ed611fc32f6ebf04399ebe1ffa1f821c9233e3d49093f985e46f6bba47c7b1812f57da10d97f2433b1f3e8810da7fa412f57d23a0481b281091d4fe91b2f6481e23fd3ef291b0fe4868228f9e5e081980f9dc53a9f82bc5b69f702e65295ef06e5dca521a293a7f241235faf302eed5f7f,0x7fbc677420b100b459ed24ac3271003fdcf4d0]
set_option maxHeartbeats 0 in
theorem stopl7_23:stopL7 stopd7_23:=stopg7 (stoph 87 1762 [0x1c90d40630370e465bc38e4400c60727dfaa4ee1c941c901c88a3ab7e3919af7e39104efff587bff639086eb3f1bc80c71f0238f037c0377010e38e837691d38638e038d83761cc720031fe618e4047c6eb03e7ce7e6cfcd0eda8de207ec31b9c1b98271076a787ab83]) (by decide+kernel)
def stopd7_24:=stops 48 [0x47e71392ee197bf47bbf9bfd872c02770cfb4948fe9274f628fc86cc0063ee69270fe08733d7c59943fe4c98f108390384fbbb594358c3f8384d3731aaa7b070832431f3c8d553d8a3f20e10018f9cc6aa464a04801c27c7e479040a3ebc070b3b8d55864e20070b4088f238f807383851e8d550c98801c2a7c47947e8431cff,0x1fe600337bb40c75f4c863f8627bb15380]
set_option maxHeartbeats 0 in
theorem stopl7_24:stopL7 stopd7_24:=stopg7 (stoph 110 1829 [0x4bc821e50ea18708bb84b535ffeb8ec41d6187ac383ee1ba865ac3d4dd6184d84d869e6e327a78ba822e0d5d9e9c39a1f386cee0ae70c3f3ea6f07aa61e4e1c83cb9a11d62da38ba5175df939b27188720e3137937a80ea07938720f2e6cad6f]) (by decide+kernel)
def stopd7_25:=stops 48 [0xb1614602b58419d8a65a672219f94ad8685632620626642576fb300199dbc0052d624b501628e8a00602b51d1067e29968029ed267e23965ef18fc162e147193881aec006733058a9f141c7c7e1d34dcbd8244bf826dad822c18ec22c883260639f7b22c86b3849587fb40c76f264300fb]
set_option maxHeartbeats 0 in
theorem stopl7_25:stopL7 stopd7_25:=stopg7 (stoph 142 1837 [0x994807508de6351d7ac95201d4278d2203a803a849101d4ccb9c4075022913758d3c07533ee019c2775b9380ea3469ee8e9f180ea14652e739f01d428f5abac075032923562ebeaeb117027e070218018c0e16081c29803d7f5014804fc71384963bd87f6510c61f72eeeec30877fd5dc22ee1f5772666e1872887547f4d20eb,0x2392bac07508e2403a8d12b8eb01d42c80ea4c4e3]) (by decide+kernel)
def stopd7_26:=stops 48 [0x61c7ef21c73c823ea7d7dc8657afb9e8019e91ed3e867e46265f42e6398d03f2900063f710b9a7d0413d1c7c7af040c63c11499fb5ad1f7bb497a7ed6940d7a3dd83c501069f827d1f0e9a3ddee4422a0e32603dd1e2101c6131a6035d018680914d48fc430116a0c999d822c9f88614b4cf8024b4fbb]
set_option maxHeartbeats 0 in
theorem stopl7_26:stopL7 stopd7_26:=stopg7 (stoph 72 1853 [0x25343b3f7ac74f074f0d1d3cd63a786eb34d3669b27271d2068ea03a8e1d381d1c8c74d00752301d48dc3a611c449e3278dc3a59187cbc603a83a511808807cc43ea32ee1d241d201d1c1d18201d41d0c2c80ea4aaeb01d4]) (by decide+kernel)
def stopd7_27:=stops 48 [0x1e8a007015ac762039a01a14d81071c01f0499b0d31931031262c6b6b3d7dc8667afb900a07382d5804933601a2c09fa8c9c400e771262cf6933f11cb2f78c7e0b170a38c9c40d7600339982c5408a31f874d9b8f379307a012279860d47d04dbac822cf38383483263c7ef23831c8fa1c73ca11f4be40061c793f1]
set_option maxHeartbeats 0 in
theorem stopl7_27:stopL7 stopd7_27:=stopg7 (stoph 155 1872 [0x58c4556e9c82161b0134c82162c40f31a2404c010b0d81e602161b03cc03cc236b12489b042c03ccc9b2896410b0d81e601d4101e667c5d77e4e0751bf14d821638b3fa9b042ccfbb3e4eecf939dbf275656a8e32d433a1325d28698070d040ffa5070cfc0e171002900858e042c71a6b38cd97cb8465f2e113737580a40c4d2,0x404304e0858eaf96fda35116e8c5c603a05bf8cb39cf9b28cdf7e4bfd78756ff35f516ff581e61021601d41b03cc042c03a8]) (by decide+kernel)
def stopd7_28:=stops 48 [0x1aec061b0122c082b108d39a98f416ae0870d382a170136e022dce443869cf427ee3268326739150b0136c045b065ec0c2a9e82d5c10e1a731381ff70162e147015ae101ce686071cce416ae0870d39e8345c09fb8c9c40e2672135cbf6200339cbe00c4e07fcc08702c4fbd]
set_option maxHeartbeats 0 in
theorem stopl7_28:stopL7 stopd7_28:=stopg7 (stoph 242 1902 [0x48b275efcb3bf3c9d6665199459365bf3228dcf24fa48c4ad770d16fd0a7593e7c556bfbfcfa3957fa25bf164f1f449cd8b5f0218cd7caa73bf5435c13265ce77e04301f28f5f02189550cfc4290fd1289cefcabf91238aaf1dfc46be1710792ae4405208a77f5f25522b1af91bdc65272767f7f9cfeb949dd9f2df82162ae27,0xb04cbb14938b2727afbb2510ae008b048c58a5b24a24d524c131d20a1052e5125892d4593ac493b14810c010c4548458a4394b93ac4821602840bdfa4762552551df967e3bf0218b8904a64924e453a4dd7c086094a77ed12cfc75fc48ba75efd3a434c1e265202182309329d7bfce5228e55f2df810c204a1486823548778cc,0x2224e5bf8c9d7a65c593]) (by decide+kernel)
def stopd7_29:=stops 48 [0xf431a100cb71f045273d7ce84dd9e8f5d96bee4282cf4b2ace4d0ec49bb062ac1fcb3d17bb2d0d7b1f720f16020d9ebe7413ecf43a6c7dcee601a269c132b3d11cb2d079b013f34e0b15845b6028ee0395c38e7264e14bd89356075580e960cc580f76028ed20072b8f1838d20e4a81261c693bd]
set_option maxHeartbeats 0 in
theorem stopl7_29:stopL7 stopd7_29:=stopg7 (stoph 142 1960 [0xc0a563dfba3272788ec77f9c8ca4eedf913e7c9c08323df9be2e8086008637f19393eff3d1949ddbf089393b54821667c958e5daa6beaf1245d7ebe4ee227cfa3913aad13a821639aa4b7e4e59f8f7e4e44ecd38fbfcf93b44e3c64ed52d93492e6e92c7976e927c7227ce7c89f3f1d7c086033a27a482a21eb2e8c89c89e5e3,0x12939f4b94ebbff1e902638f7e4e6d20419a923efc0832]) (by decide+kernel)
def stopd7_30:=stops 48 [0x4ef20936720ab611fd8296871f9e4430a686f62434edae28d6f4140e3abd8c00dde327f0eab7b7f983a580f76030dbd8245b984159ec43418d3b9826c0300b163bf651c2019ae681c84df2ff8800cef250533e824d4f5037c800cee252d0e3e3ea06425f6ff30019bd94d09fc4864fd02fb0019b9940e3a3f85fd408c8a38fbd,0x28e101]
set_option maxHeartbeats 0 in
theorem stopl7_30:stopL7 stopd7_30:=stopg7 (stoph 194 1876 [0xd51dc8359c7879c76e0048030fed476d03dbeffce3b606cbd508fc7bd076b0d02f43e96fc7c7bf0d4291fa24f87be0d3234aa02901d59b7d224377274a91fefc7bf07be09c7e0290cec3f1da4d423b406ea3b39aed1a1040a8090063e02903b301fd8eca04960476302eb7c7bd005207620d08706f8f7a58761079e1c04184e,0x7c30d3091f994fb7e3e183df069b34d1f8f840f8237c7883d847860063021361085420f7a0f086a3c19180a61a48618c78200730da6d8477c0d01208f8ef64bd56f9a3bd0cede1bb8ef07b1e713af1ddc05c43a90e3bb06fadf03083c908ffd6f9a3ba86c7843f87742d8f804bc7731ff29b0140]) (by decide+kernel)
def stopd7_31:=stops 48 [0x750fe33b37d06c97f1fe8e5f20f149da03d91cadda11ec246c1398e6fa84b4424bc40bb53fa0dcdec2965fc2ce397eead08fe0b767b10d026cd3ad87959ec40325de4722ce4612a1c68b679104816f66894ed2728d732520cdec16e9fc3035d9edf040c7738cc08bb0212cf621a2869d6c326c047b013acf6417ac40014393f9,0x85a6cfcc96b9b5e53d94200803eb6d770d]
set_option maxHeartbeats 0 in
theorem stopl7_31:stopL7 stopd7_31:=stopg7 (stoph 181 1854 [0x28675f012836ef2fbf80941b08f420090463e003d01cc0481dc79f0048038f8e0f8c6bc79d07c807c500530829b07c20d1e70e60298414d83cd83e206d7980e610f82047940d026026fc7c79000990838f8e37c78f007a0878e15c063031e34f6e8838f181a04c0412f87f6bc78b00980838f8c0f1400f810f8a0f8837f99a41,0x355fc63e506db69a3e5068bb0f900e9c53b7c7bc0dcc10f074d1dc37760edff66c38f7000c6463db9ee9f1eef41c7c92c41b8308200e3d59ad8d84380f540f5200c6399c7a80063236f8f4e031e1461eeb44ec20807a6351e941f00660240ee3d216c04807a32de182840f445b012001]) (by decide+kernel)
def stopd7_32:=stops 48 [0x27b10868df0b9865ed28e3f9214bdbfcc005cc31f7b4a284a184a087f109081f2785ad3e8848d742ae5f4d35d0c29bcb447d7fc433bc824c00a3e8f692cf884990fc749068fc2e6a769000a3f396c1734bf0429af52034c01f536927ef13fb5fd1afa8d7b40b4c53127a9ec5a6194e60c114e722d34bb000c1147d7a085a6bf,0x24048b7323da7b0b5b398848ea61575734818d1fa98c4c]
set_option maxHeartbeats 0 in
theorem stopl7_32:stopL7 stopd7_32:=stopg7 (stoph 66 1995 [0x1dc37fe698d0cd364109a1374ff66c85c62dff9b17aaa3f3430bba6041802c02c06d0d80da6a6d337ae3b3ff34226fb9baa6114feb5a6112d4060235fba3]) (by decide+kernel)
def stopd7_33:=stops 48 [0x7c27a0815f5b161b123f920cd2bed871fc2ae0915ddb0a3f88223d9a4be157d4bbb60c36041ff236ca405bb421431334d6d2922f748336da405ba8410c4cd2be9490feec31b4d2646d910a0b99a6b694744a2a7b481516f294344a0a3d884840fc9616b6791091d642aecf269d6412691ce509e2987a6829be520c6ae48300fb,0x252c2d69bc7728157346a7704fa183]
set_option maxHeartbeats 0 in
theorem stopl7_33:stopL7 stopd7_33:=stopg7 (stoph 77 1996 [0x36137d861f45bb37617a9be61559859fa2fd08b2289c6e24138988de6690426fd7fe1366fb348d34d97b08443361366cb3ce6cd91a5ecd9673609b]) (by decide+kernel)
def stopd7_34:=stops 48 [0x979834c537513d80410069a7f13d8bf040d3007c6627b17fd01a6966010a678f9cd2a68951177d03ba00f8ccc0bc55f6c886c78fe4870cbdb6347f0444872e894f47e29340595819960914c9060314f86c20526a032d4329280d935f0a9a469d1085155da59137d2121451f3ca534bda4dc3293ef294d1fcc05ad27921451afb,0x32bb7314cb4dc4e281a6c1b989ed041bd8a6f29993]
set_option maxHeartbeats 0 in
theorem stopl7_34:stopL7 stopd7_34:=stopg7 (stoph 113 2012 [0x3861c2ba0d0f59bac3b796b0e5d62fbe0e419aaf0c3eb76167d74eafbe8ede9aaba3ceb3759aff0884b5859b3706ce3c78e3a89548c4e36e65925120b3c855ec51231e6412f64512088bb2c7987990423ccafe11611e7ccade63a7055e1b361]) (by decide+kernel)
def stopd7_35:=stops 48 [0x7bb327a7ed9b4ec13e8f874d1eef72366501229a91f822d419333b045a3f29bb12aec056b0833b14cb4ce4c9ac4acb133212bb7d9800ccede0029bb12ae80ad4208fc532d004bde8799f89f41229fdb2e5ec4fa0051f3c98069a5f388c0ef13db6551b263f89ec323da555827b6029580ad6103034c00d6cff3]
set_option maxHeartbeats 0 in
theorem stopl7_35:stopL7 stopd7_35:=stopg7 (stoph 95 2027 [0x13824e09442ab8d08855d6128eb0eb365234dce2912d7ac621209a6943431372887aa073ee09ae8c5ba32c93f3ea9bad5d610fbd804a0d343d6710c3bb9a41870e6a445d828dd6194bb3524439b2f20eb]) (by decide+kernel)
def stopd7_36:=stops 48 [0xaf849d80910ccf608b6078fb7a5743684367c3f986023d96c81c76b11fb2d8a38e346069cf33c9c188b7b347a76d9d44ada7b7f98245bd8415ad8934f3070640638ee609b6b608b00c02b58415edff1001851fbc869cf23ebfcc30c45bd9a3c027e95b0fe0810ec7c2368fcc31f093b0122a7e0ad7082c080263c9c77d026e9f,0x38d022d81e3f6b6d1a7695d2f661]
set_option maxHeartbeats 0 in
theorem stopl7_36:stopL7 stopd7_36:=stopg7 (stoph 131 2038 [0x7bf7081d65bdd1c3776f70fcedfc3eeee1fbfb2090f3dfe99a389bd12292f87d87efe211f866f26ed134df70f50cdcdd7e84a21899fa53c51cdf657708fdd0fb770cd0fb347e695141137d866843eddfdf61fd7f57d8701483662410cc4377979a60875b704dccf82425be7b4e0f18864438621b39f10e404c01fe257c507]) (by decide+kernel)
def stopd7_37:=stops 48 [0xd3871c60e7a0d170a72e2073c3909ae5fb10019ce468ac28c052b082809970156e0d0c538ecd1c051b9e8345c40e426bb7ecc00673b28298055b1a0063f116981a747a194e445a7034e67a0d17103909ae5fb10019ce7130a3081815a147c3d1949e5f3b9b4ebdb6941f880c122cbe61404d8638793db]
set_option maxHeartbeats 0 in
theorem stopl7_37:stopL7 stopd7_37:=stopg7 (stoph 265 2043 [0xa9641eb0804f022f35a7901b437901808f5aff39d6590ea82ce71c5900f02d5598c31e17e0308403004bf5146bfd603001d320e0528110e05280528310148d4061005203814a380a503c950fd72e51eb5fb89524edd631ca3128a45a3bfd69e534c93374d32b72b7201d024c5d40a535a62de21b7abe37437f0cafe1f6cc3343,0x39537f9244e45018001b45480a508380da2349af4b922e524c0a53587ce654c0600b52029420e685284e72aa60308405285125d2652665244aa480a400c0655201842028c88a7b129485c814a18b4752030003089809e16449f9f24e314952c814a00da544c0a3094c83162524c0a50ba4da5c03c0ccd0b2780c0653c77164c7,0xda52a4060006d0e24060138f2036846929a74c60301af390180248936e9925]) (by decide+kernel)
def stopd7_38:=stops 48 [0xc197ee606677a1817720c7a2996099d808f602754fff380df70b3821c38e3072f068b881c84d76fd9800ce76514ff4381772000fc02d5827167e60d2582236037d85982182a5603958698718c19e8614ce5a080b5704e2e7e70692e088dc06fb859c10e0a95a040e500293bd]
set_option maxHeartbeats 0 in
theorem stopl7_38:stopL7 stopd7_38:=stopg7 (stoph 285 2099 [0x18e43084300e217c2178157e2e321740c7801b8cfcc550180cfa60301a90b826063842d841c19f38901804e3349d7aa603018e42d042c80368030842c00301a90ae278e42b0036842a842a00308030041b98e990a61d4eb36920d84c06005eb214801842144018020d421404c5d47a31ea059003684278980c0109c100c067d3,0x90f407c643c8675197443c1bf5fefc8771a3a5fe3e7c87635bacf90c210c63a321d4c721d001b4018421cc01804c87231c06d0871087013d48601c43119f710de0b16030843704368280c06a990ca00da6380da10d810d665d58e42f92c699b8c590d410d200da10d010ce2643300270290ca00c200c026432042e86e4318431,0x7431d4263145b9ba6322108c07435220c01d0cf810a110c11040bb7d7a9102111a476e44018f1a64460445843f89e390fc0b4c88a087d131643c91b6490f84699112111010f62641264d110e110c110a19549997444204418441044092910010fe10fc10fa23a605e866510f06a43b802906453454980e210f810f62666d114,0x5912c112a112811262644782fe2634c892089125224037223801c44c591b444782fc4efc88e0]) (by decide+kernel)
def stopd7_39:=stops 48 [0xff866764494223a0e33f0c0b1676531408ba0a7d05868fca02d58f84251f8861a63e715f940cc7629f60b0d8fca02d5c7c212a7e21c34e3e0d173c3909aedfb30019aeca6261f8872f40d760a50ce6620167e2d7500201b1e9a67e1815acec9fe8193414ca099d011e809d27ff980df61660865e699a8df822070faf]
set_option maxHeartbeats 0 in
theorem stopl7_39:stopL7 stopd7_39:=stopg7 (stoph 161 1958 [0x1102114a3a4a645209904e114667c8a203c19008a1089f1303c42720948c8a0089d089f089e13227097575227803c40f2090df913a1138139b97d603c01e6c13000bb089b0dd3161e9e387a644d808102c580e80b0f01d0cf9124010a13aae17a9122010a638b8c89a089913c71699130112e26448004298e1e8e6e301c428e3,0x28c4c9c5ba38dc248b00dd34f1c9c8b013c77464f8e4e1e457004c84f1915e26456802196e4e4e1f187a6457044884568e539fcf914410542645304f18ffe1158114a264e43c841496e4520414099156115411521150114e114c]) (by decide+kernel)
def stopd7_40:=stops 48 [0x1f66091614ed81056043508d39a9818767624d66608d604ed8e7f380df70b38fd98873b072b869c38e300ce662a16026d40811600f8ec16a82714fc82234152a03945fe20ccedd07671303724079abf0414153b05ab04e2cfcc111b054ac072a9fa072135dbf6788339d876581b91bf0403103453bb]
set_option maxHeartbeats 0 in
theorem stopl7_40:stopL7 stopd7_40:=stopg7 (stoph 198 1903 [0x1188118611461105c118411821180272e43d041698f9f22fc031c2fa89f3e45f045e89e381641178117667d3028c713e7d30f02cc16e8cb3e982082645119f4f54c0c708b531cbeacfa645d045c9aa78fa816411702645a09e7c8b708b2030808b6032508b5093221022c4028c22d04c0a308b308b2150f4c0b325c8b11328d3,0x5c235c2358d646a841d9ffe9916a1100107011082607f846a043f8991a601fe106e11a410fc106c2646884680467844089914a113e10fa1106a119c119a11921198119611222645684480432846504608462045a041984520441904600464843e041884618464803404640a918e118c10f600d0118a6a41809cb9166105e1182,0x238823840dc82380974c0c207f6037208c1a237c974c8de037208dd08dc1322d820f4236c2360229c220f04c8d708db08da08d913236023]) (by decide+kernel)
def stopd7_41:=stops 48 [0x114801f9dbc10c01198100c553f134b0f9c34d6e08106c08da07851fbe7cc33f040b015ec7a201a2e09958239603cd9da58599b6a581013f7058ac4afb3b7d9916d8fce037dc38e3064e14bd81d5676fb3074b0662c7e690037dc07bb071a40c1c16ab0a92cec4b6c202b1c82d5c10d2634e0e4d40818600fbb]
set_option maxHeartbeats 0 in
theorem stopl7_41:stopL7 stopd7_41:=stopg7 (stoph 224 1717 [0xe0ef2108811e8053011f011ee11ec05301140110a478ef00d6e1086100411ea11e8045011e611e40701a023c802a823c423c023bc23b822a822a4210023b422a8d647609efc8a835907e11cc11c411d0268e475847509845011ca11c211c611bc11ba2647404748991d011ce11cc11ca11ba2391c811c604502a0b881c777093,0x411fe11de118c2a987912810ce11fc11dc118a13cbeb0180243424304c90b0908090a0908090a08ab0781084909090908090725c8870780084800b208470847134c90609030905132410240c1dfc4d31df84d3fd29324082404977e991f626480047f847f047d0991fa0efa2647e03be098ef62647d847d047c83bd0991e8116,0x123612346a48c81f19218120a01e211d411b2119600e60f040d70145469567c91809161c48b848b09919e10a01006469922a6381e24645e045c04360427803404649293c6280a6271920011e2119013912c11124b90d4109a10d2109812281226122412221220118e121e07921c112a11104b90d01096015]) (by decide+kernel)
def stopd7_42:=stops 48 [0xd0c538f4d1c051b9c8870a38405380ab63463b1169a001a761f0062703fec147080069dad0a71c88085b82fd606ec02bb6c088ba900fc0b53e1d155d9f89ad8f864403377433767ef9f043abf001bd66ee852e018d848ecfc312c0dab3d0cdb03aec7e2014ee3e0876e314fc196e035da0416910013bb]
set_option maxHeartbeats 0 in
theorem stopl7_42:stopL7 stopd7_42:=stopg7 (stoph 296 2325 [0x62e3a408635925c125a2b9f949c92c354c92b23474d527c7248c24842474246c0f8c0530e3512295897a94724a824a424a0249cc702a8d69ec9fe9236892635014c652a5ea24942490c0eb33a2a68c6a44ea32488248024702468543e39699742480ad53d65551246124407c6992421240126c5248f8ed2114048f048e848e19,0x25082504250001d024fc4f5a62ea0529ac93e093d1324f024ec24e00e49d049b8036849c049d06d324e424e024dcd69b8bba2ee93549c5e7dd8faa78f65375251d17d569379252517f4e3028c0a4c93609350934093321a493203c9313ea48ba29a8c2a2a940954930130ffc929e8b250a48ca30e83dc4979113acc4a70b8c9d,0x412c207018425802554257c25782574a26932570256c3743a895a03aa095909533592b012ae12ac1b255401802550254c0e4a904a88992a0129e12960725380e05284a681c0a5094911c94b094e094d15d66c94c094b31aa2528252444ab59290128e128c1282264a204a000369bf250c24fc45eb5bff4c94509410944094313,0x9497b097a0fda4d4ca01b8d64bc84bc04bb84bb04ba84ba04b984b904b884b81ac96f096e096d096c096b006e03aa096a007824ea25a45f92d012ce175484521344b304b284b204b19292c]) (by decide+kernel)
def stopd7_43:=stops 48 [0x3e10133b8f84011ee3b0275ceff380df70b38fd58870d381e373539d9c718395e270a39dbf73a1cec2eeb7208809e4fc6d5a258d1dbe6c47ecec732c2cd980b5704e2e7e70692e088dc06fb859c10e0a95c072b869c38e307068ae147014ad0220e3d0265a040ab00293b9]
set_option maxHeartbeats 0 in
theorem stopl7_43:stopL7 stopd7_43:=stopg7 (stoph 474 2393 [0x6842680267c26780180482899d099c054e693266c02946428392f400e812d012ce1133413321330132e132c132a1b2650264c264826442640263c3707ac0294d64c704c686c98c098b098a0989098803930e1300130c4a4b304c282930813061304014a13021ba7740f584be04b1d64c004bf84b184bf003684be89ed12f81b2,0xac018426dc26a44aa896f2526d8018001b4364db84ce895d13302c49b62501804de21c3cb09b509b4006d09b309b2099c12ca4d21a265c0230d61c9b109b0254c04f09af098109ae09ad09ac09ab09a20526a8018026a44d69326a0029401b425f475a896a09a703162526984c0a509690b58701e0b3689a509a409a309a2252,0x704c5003684e684e604e5803084d009939424b44c484b884b09ac392ec12ca133e24d44cd00368993926b2720271c271827140184271026d8270c27082704270026fc26f8268826f44c9aa09a7099e0f7a49e89bc099909bb09630380da12fc3a944b81281646a4c401e7803684dd09a2b44dc84dc12828c253403004c389107,0x4f184f104b404b384f081c9e009a49df09de007409dd0ea6a1aa8a97e72d07277001d017ff4c9d701ce09ac15263825fc74e897909c605276c018426b84c980006d2527684c0c709d909d8098d09d7017d09a1124a263025c82588271826944c9780966359316264eb04ea84ea04e980369280c213a413a213a02604384e784e,0x7e807c09e809dd099e0e240850a010a0009ff137529d2aa8289fe09fc0d90b44fd04fc84f3871513f62603884f304fe84fe04fd870513ca133a13f42618804fc84fc04fb84fb04fa870d264f204ce04fa04f98ead13e404b2010a13e213e013de3ad403a04f704f684f606c9eb09ea09e909e809e709e609e509e437e6751c94,0xe0428509850404f684ef899434143214301426010a142e0132142c142a6b942800e619746dd013007746a9ea2688369284c021427c0284827fc27b027782844284027cc37289eb09a10a0a13283c2838283428304cdda27a8268037a89e9099f00850a0b13282828242820281c27e8281828142810280c28084c08509ef0cca3,0x510850e8511851104fa06cd00e813dc1348144214202651004f7003a050f850084ff04f886551b5404c0b2d3a154ed13461a4943c143a14260176010a2a42d6b2870286c0]) (by decide+kernel)
def stopd7_44:=stops 48 [0xdaf636b58ac407fdc224b088ec7e701bee1c71802c5c298b022ecec32ac4b3b397c2829f71e8586e760b571bfcd1406fb8f4109708c2e0275c1efb9d8871b2ceb9d9a71b38e307313831168a079dc7621caca0295c100b3b16bb0806c720b5704340ad34e13fd8193676151625958e4802d567a044000a653bb]
set_option maxHeartbeats 0 in
theorem stopl7_44:stopL7 stopd7_44:=stopg7 (stoph 302 2546 [0xaa54c4efca350daad5ac0780a310a2d110a28a828d028bc4ca330a321302ec28b002144468a290a2b114a368ad01761462145e14602651788e51705168042851608ad145601762af41b381e65acc69328a828a43629b945000dc6b4d32898287c28449a68a190a1d0a0a0a270a2616ea9a9288428642894289001d02884201d0,0x4c294829442940293c2938293429182930292c2928292429204ca380e2a2d29b403d131d639521257529f45238a754c95252523002180340523805d852300550522805d88e51488148614841482148003200728fc2968a3e03947a1478147626078851c0a9d4b49474010a1472147001e2010a146c146a2a51b80428078851b0,0x34050c85339ae5330531852005328531852c85320521130545494c614c426531052f8520930d46494a214c226530052f850c852c852880b7052f052e852e052d80b7051c85151294ca026498ab1ba8e92b68a5a0a5900850a170ffa02ec0e52c050b85278994b0146c010a14ae0c4a170a550a5600f10a550a4e0a5400bb1329,0x1508150215064b9499504150215006b29fc4e504fc29e029d029b829d84ca7e0a7d013f0a731329f029b429c83de8a6c1329ec29e829e429c43e2933da8a6b0a780a760a7725da4ca760a750a740a730085153da8a720a71142a4c0983594e014de0797ab1aa4ca6e0a6d006d0a6c0a6b0dca6a0a6935a6994c04bf511253185,0x9a654385430542854089950615000360]) (by decide+kernel)
def stopd7_45:=stops 48 [0x876761bd6662976091d9d862581b5672f820336e3d075dcec14ed6620106e76f821d9be0818e3d467044ae0275c062b80c76846473b134b0d9c34d6608106c08da07851dbe6cc33b040a8102bd8e416ac138b3f30446c0210e0a9580e54b10a7dc7a0ecb588532e3d06e5c079b5892d2d7609b6200f9b]
set_option maxHeartbeats 0 in
theorem stopl7_45:stopL7 stopd7_45:=stopg7 (stoph 321 2227 [0x54500be854e09953e153c2654e8043854e054d854d0995321432151a1530152403606a059054b89952c11510260a3053400ae8521054a8534054a0549854688e54905200aa654888d501661520265340059851204fa020385478547054685120483854604f90514ca8b11ba01b82a282a244d1ca289001b82a204c1040060093,0x1091909bd0aae0aad03955815561554072aa42a5c26e8291c27f026dc01a0291827e8232426d8940530aa835d329ec291427e0232026d426d02a9c2a982a942a902a8c27dc231c26cc02a823584ca7a0a4409f608c609b20a790a4308c5359544148223aa8dd1520144c151e039c153815422699540018e13e613b34530054a0,0xf82af42708251c2aa094a4a0a0408cc35d3d655e04e08554055d854d0543051904ff84658467803988d53b344e004df04a884a3049e855d054c00789ae55c1a9572010a1428072ae02adc2ad028502924280c26fc4cab60ab50ab41328b00214247c2acc280402ec247828582ac828502ac02ac4249c4cab00a480a020aaf00f,0xacc0aca0a980acb132940282427142b282b002ae02ad828582ac42934281c2710014c2b242aa0014c2b202b1c2a9c2a6c2a1c293002a828f028cc2818280024a82ad4d72b18249c014c4629d7a2b142b102b0c2b08270c2548252024f82b042b002afc2adc2ad42ac8249c02a8292c28ec28142478014c2ab42aa84669d8a2a,0x15aa14ba2653f052e050704e6053e852d850604e5856a052e856984699acad209ca008508d13595a21392010c11a06b2b402a702944282827182b282b3c2b3828642b344caca0ac1]) (by decide+kernel)
def stopd7_46:=stops 48 [0x40836046d1fbe7cc33f093b3b040b1e9c718327021a4c69c1c9b0d22c06bb0186c048b030ecec11aa0413b0c7c73f901ca2a143f10c34a7c13671897144b7a0a8d03ca834cfce28116c18bdf040cf47e6ef04167d896d4782064ec4b593f0bfab30445d63f02d542abb3b135b1b0c880666f000cdd833b1760810e00f9b]
set_option maxHeartbeats 0 in
theorem stopl7_46:stopL7 stopd7_46:=stopg7 (stoph 111 2509 [0x7974cae40ae30ae2132b84972b78974d3978ba8ae0132b7c2b78974e5cadd134cadc109a27270f42a83c5c685d0b0f4d0cac743683e3972b6c2b68014c8c053138d32a84298428d0289cd78be89db09da132768297c2844275c289829804c9d609d60a9f09d30a9e09d209d109d109d01327404cad90ad80ad70ad60a0f0f9a2,0x104a943d32b9041689e5cae80ae7106a2b980f974cae325d07a2b940f4e5cae2108a2]) (by decide+kernel)
def stopd7_47:=stops 48 [0x1008371e86380c76846471e816ee0794439d89a54d82041b023681e1476f9b30cec102a040af639fcc0728a8547621c34e3671a04db0712eeced2eac4b9b394b8b12dec151b1e83cae0870d380ad73b38e306ab0459205cec10ea7c31a4d9d91151f8bd59d8624333d2d0a0631f8806bb8f8229063ebb7408402dcfbf]
set_option maxHeartbeats 0 in
theorem stopl7_47:stopL7 stopd7_47:=stopg7 (stoph 122 2253 [0xd06895f415f24bbc4af80add25caf32232e5791312bd42bdc4aa8af62a295d15ea5c532bd42bd02b742bcc2bc8afcbcb95de644adf25e5d32b804b28af13632e57812e57805779d14e5e5c0710aee25c06825e5c0f30aed0aec08d40aeb03c8d208d011ca3a9bca56e00298995d24b95d425b51a61e995c211c4ae912da2ba42,0x57d857d86e57f9295ee00a614532b802bec2bf8014c0e57e81cafc0aea134a68af0022912bc42bc42bd818cb95e215ea2c4afb132ba8972b]) (by decide+kernel)
def stopd7_48:=stops 48 [0xf098fb6d51fc20a0b1d8414d31f1d5a3f840f163b10cfc28ec072ab7d4698f3519858f3525f58f350d1d8e83fac056b3f7de859d9f960d9e9a555fea38c6f0813ec3fcb531bc2dccede061c7c2c4bda3f0469a4bd04979633fc0b553b135b1b0c886666db3276f9b043b088acec312c0dab392d0b1f04066da7a04203ae193bb,0x633fa4cec26]
set_option maxHeartbeats 0 in
theorem stopl7_48:stopL7 stopd7_48:=stopg7 (stoph 100 2816 [0x228a394b1bd6a9c65124f1c3d5763a71c513e3a394a1e51e3e3879bc706acc7cf83562a0d599fd73e0d591bd13badc3e37a28946f44e1f1bd14406823972c7cfe6301808d6a35ad79d8a8a328dc403001c806031c5cbe38b4c9d371079276e9e62ca8baa30afff2]) (by decide+kernel)
def stopd7_49:=stops 48 [0x40b1e8ab4d3374c0a3f12d9a63d18cfdf3e1374cc6e0a184d1fa604fb1f7454750e4cd31e0e4cabec151d498abec1a44d31b7e8dbd46dda052d10c2885f47e0b560863e1475030c1cac1c2a3f7a061a6347e1f05ab0433f0a3b01cacdcd33f38ce409166edb946dba15151d080d40911bcb0203625fd83f74c97e0840414f9f,32]
set_option maxHeartbeats 0 in
theorem stopl7_49:stopL7 stopd7_49:=stopg7 (stoph 135 2267 [0x7d397978c3e5e30f4c587a61e9e3e3e7c1300ae00ae013063c4de9fda8dc47404e58a81e1e47398e47318e1e58a09cb91ca638b0f4f1f3f2e56f88e05d94f70b2b78238cb727169c647101f287cba647092e9cb8790b04c08e5d3970f0fcfcb9138bb72704c0474e5cadd0adc9e5d323802b74237c9703cc4e5e5e3972c4c2c7,0x272c6023b89701304723ac4cb1423977fe1e09802cb1708e909f3e1e1f2e9962c6]) (by decide+kernel)
def stopd7_50:=stops 48 [0x8dc342a7a0e281d2c183034435a3f043a9f401bd621a510ce408a9a8200a3fe3e0a668fc26ec7c7aeafd005058eff301bef18f1e261d8e930ac165a9e09258e82aac1f1b3f7de848d9f89cd9e92255fbcbccdd3068fc2f6aed00afd8f5e1c60d32a406976092505da8fc13ea7d06e4bb7db8278c0f84011b4152c5f823080f9f,0x9da]
set_option maxHeartbeats 0 in
theorem stopl7_50:stopL7 stopd7_50:=stopg7 (stoph 205 2287 [0x232cbc2cb82cb401b42cb051a8b2b00600b2a1c59485940593858e85930592803001cb2400600b2309c0711ffcbc72e034059101f180d00176638b9774659091cb80e238b20148a270f8c071149a4cb1f0b1a00aa00fe0b1e0b1d25cb1c0b1b0b19006825c0aa004e0b180b1b09cb3f2e0a412e425d04e0340e2c682c642b797,0xe47a04f1a393c6479819112ee27972cfc8d42a7167c13c6a1d63a8949e7e5e3093c2cf42cf02cec2ce897093ccfe3833e67cb39019f31c19f33fae7c19f0b3725cb3000710b380b37006800bb232c98972cd82c704701c40214c774659a858f88e59a003880428a3546592859a05998599003412e59785988591858f1ae7cb30,0x2d1423f4502a3274edc8fc1c4f191f6265a085a205a18991f41684265a0847c98e47c04e59d859e81e47b92e59e047b059d85a0047a98]) (by decide+kernel)
def stopd7_51:=stops 48 [0x430d29f1329c621c510de811c9a60ccd0219f851d80e561c67256e0f30ffb1e03ccccac74663079b1e03cd316c7498967efbd14cfdb8eaf41e610b60633f09ba827e09f63e86d47e2058ac7cc8e8fcd29f1629c6197d1b8a4fc10ea7c106f580a3fe63f09bb1f1ebb3f15fb3d34cb0d2eafc1027d8f846d1f9853e08102c8fbd,0x1b928fc]
set_option maxHeartbeats 0 in
theorem stopl7_51:stopL7 stopd7_51:=stopg7 (stoph 135 2882 [0xe5a805a904e1e5a782d38c06823972d4416e8f1c07138fa8f1c5018004104cb500b4f2304102d382d34e3e8b4c33e5a599f7169400c00704100180478fa9394b4931f3f8f20513c65a489c8358e4f1f214e2d2027c72d1c7168c48544e1f21d079393f23519387c64e1f99813225167c9f5c0991289cadc25a302644a2270134,0x76396b047558e4f8f1dd0b0f2d5c8f2b1f8ea0f0f8f6a5cb560b55152d502d4c0f01b47ff8ea80e24be3ea9820813a76e1]) (by decide+kernel)
def stopd7_52:=stops 48 [0xb6265c106c7e319b876ce3132a8fc2a2718f4106c4c9b0ac2c1009f61f18adf95263f0e9a843131ec1ecb3b7dc8ca59da6459c88dcc4c79021eca0236690fc106c18c130b07b6c2a8b036ec1c4b080ec34c7c4c2a301b76024e69898d47e08134c7a319fd2068b3b439a3f09bb1f0a0b01e20d1676dcb27e09f53e0b70344fbb,0x1f6e3181d]
set_option maxHeartbeats 0 in
theorem stopl7_52:stopL7 stopd7_52:=stopg7 (stoph 149 2899 [0x65b3803889c78e09304e4e5b312f6e4e56547f45b292f22d16c816c607c81426582f4804185b1004412f2fad320d1396c201065b96c016be48556f2fb1321d4b96bc48b41e21c0041830c02f4004405ae85ae12f6e5ad96f2e04416e1e04181f2f1a38b4ede5c9d1e46ad53cf96b016ac044b5a0b5913c78cb5503e48a2fffc7,0x2dcb7123b092aea32dc48d37ff1a69c65b705b8012202c9edc9cb6f2dcb6e0244232db42db8272dac2d9cc72db44cb6c0b6b0b6a13c7c704988f9ba4e5c716980c216d2014a638be728b68230e05291a]) (by decide+kernel)
def stopd7_53:=stops 48 [0x51f886192589a3676fb914cedbaece440505864944d1a3f1059563b0728c66e65940396933f6eaa3edd347608763e69334c4d08bf041b5347c3a687fc8426881076d8dd12267d9f968cd33d4cea3f0ca9a61e8c717065ac22e523f0fa66d848b503c47faced336848b47e3e5505ed332cec7ca8a4719fbcf95951b9e409b9abf,0x8a75026ecb1ffc4fc404dd8fa69]
set_option maxHeartbeats 0 in
theorem stopl7_53:stopL7 stopd7_53:=stopg7 (stoph 105 2930 [0x9cadc9c9c83ca34f29e3e3f7f49977f58e9e38a980c21014a1befa8b1c3814a074d1cb5c724e32716e8f1e54f505c8cfe3a69db87a76e1f1a7de507a76e9cbc76e9e393db8b0f1894b8106107a604289814a07c7171cb814a07974c83c91f54c3c3d34e3]) (by decide+kernel)
def stopd7_54:=stops 48 [0xc19d9a7610133187e3d053b0106c18bb06032d8102416014ec18cfc1960d763b0a5b3f34da9f6e2017ac029d416918c6eea0365019b6075d80a76020d831760c67e169a4c76201b2c0c65267e113063b1e872d856967e5a7605e59b9695420812a76319495f820cee43e3d0c8906337a41475026eda3ffc82234024d284dcf9f,0xccb3f7]
set_option maxHeartbeats 0 in
theorem stopl7_54:stopL7 stopd7_54:=stopg7 (stoph 156 2944 [0x7a4c83a8ce2411b8c61e49ced4119be83e233bd638466fa0f98cef5194ef59fe99b2883e75a9f2a34cb3edd22229fd2535021e7a94375830d19f29a9374604181f9f9d69e29c64892991a481064e94d14cb21f928ce958f94ca6da3668a328ca319b351c66d538addc4041899478e710f58d473e914c91f54dd8e4e3750510f2,0x38a612d0912092828e3ac78d4a48dfab78ce0a9ea922403991ec42440ae32f3cd64629e422a80e6273b5271ac43e7]) (by decide+kernel)
def stopd7_55:=stops 48 [0x7d98644676cdcc628de54769a16119588796194588776155580c75021f231f744655021caaac6f1a378513528e8476c4d3866d811da84269d409bbe80eb866d0fdf761c957e20b52c760a7041b1b876d9f9a754fbb1027563632db0cb2c0b2b0332c122b018acfdf7bd99f84cd9e8cfd819b6075d9f8c5d2dc108303139f]
set_option maxHeartbeats 0 in
theorem stopl7_55:stopL7 stopd7_55:=stopg7 (stoph 182 2974 [0xca4294f25527d20398993844826328098c8a4aa634c924aa538d3d73e0b918f9f3a683c172250f3aab3e0b912f43d0c562652994b4d0f449a46a31d1352e9d0f41158d4354452794a948cc4b1f3f213253195b468d1cf478550f59ce425a03f52338aa3715b84b45b9c5540d64e1a715b84b41c351879c559f689ce71c3cdfa2,0x3384d16a5459b7272a42b21f44d01064b91a3544d13aa404196e41f4454b9a1544d2a5455078214010667f39f2b7cf93ea9b883c83c93970f4c130132739aa89ad53711cd51c6745471a76e5a51d54ae9]) (by decide+kernel)
def stopd7_56:=stops 48 [0xf30caf681b6c006773282957c1260ab61f8d0c30a3eb9840d80a16ee81818b6425f6ff30019bd945fc14a841a2378284bdc0067730528a4ef68a049828c01f3f1f387f1969bb8f9c02230ffb40f7610069d9ec362ab410d6790c1a74f3000c95f3682128281a74fe1e72fa22d288069d37da13ca7d6f5a37a45f820c8b79cfb3,0x1a2e2072135dbf6600335d824ca0a3e1fa06b6f]
set_option maxHeartbeats 0 in
theorem stopl7_56:stopL7 stopd7_56:=stopg7 (stoph 172 2044 [0x81407e19024071902201e8064080687d6009005d01488f901e07d611a029007a019798101c331fd880d353a203034bcd0219798050e101600ce0bd480a010525dd864049a87d6179600a410107b74b979647ad7fef9865e51ac6414757daf32f2475bfad94612f47e43f1feb26feb2b0fca3b0fedc25e5012f24f6459aaba3c7,0x9ea987d4bce130faa7a979600a426a80a407d537049607eb7fd5c228839a6855bf8136103a07c1e8bce0240e12f0148206c704960784bce03c81a3dc05223f1902a0607a01bb03d08c]) (by decide+kernel)
def stopd7_57:=stops 48 [0x509fed0323d86d4537d10e97f1801bbc614814da7f08eb3f30d7c15e29be863d3f83ddbd9a7dbca15d82d56f640514de5b0f35810566a6f63256f285567b2ce0870d3871c6019dcc136c045afb0022967910c34b7ca066f63194fa2014adbc402bf900d3eb05de40337b1838a47d10cfc1a2c40c84aedf6600333b28409320bf,0]
set_option maxHeartbeats 0 in
theorem stopl7_57:stopL7 stopd7_57:=stopg7 (stoph 191 1982 [0xe10e41d81c7eb3f0c8390df720d8f701482f6c2f68f106a17b24bed848320dbfc2190627b0d52f6020c00148d7ccfdcbd7082e39e3c3e20b4775a2a3fd672fa7e197ac78829024b03cbd50241416fb104e73dbeffa84bd43c4129ef98632090f7cc3a9a5e984119ee5e91a904433f65e61ec65e88a97a0264f1979e12644e2e3,0x338082842f0ebf90ba1b81e83b2f6c011021480f5165eb05ea1190a200a617a23a10cbda085009fa80e617a006dbad97aa738fc4260efdcbd80bd3084b1dfb864260efdaea5eb85e904250ec84323cbcf2d343ea5ee93f0f521041fcfc8403d8752f709f8641f841f1afa7e41e11]) (by decide+kernel)
def stopd7_58:=stops 48 [0x66f6307d09f44865f902cba5fdcbd85dc4f29f4b564fc6367304193d0023d96c1eebac806c59ec11ec04eb39967041076304e9bd8876b38e300cec608b00dac2129bc42cf285f61b43b9890d4fc2ee41c13c866e65ab008fc36a297d10e8fefee30520a6c7f08ea7efbe617f0578a5f431e1fc40a6f60934ec156193db434ff,0x11e8d813adec40656b60bbc8]
set_option maxHeartbeats 0 in
theorem stopl7_58:stopL7 stopd7_58:=stopg7 (stoph 243 2143 [0x4be7397a21e467ce5f3802d843c06817a17cc47cbe600750d016c6fad9443b8cfd0148d553405200fd358b21bca78a5f105f285f2043718e5f181b5b9a32f7c07b4d7c43691fb96c1f3b7e76c5ba321a4f614e05f105f085f004341ef9d808805ebe219c0fbe7621a49f9beec43300270ecbdf0865038a5ef12fe77f01283656,0xfac8e9f18bf66c6697d6462dd1813e1a03e044514e18cbca032fa0081b011101825e981b3cae88860bea026fb9a5110a3397d47b91040405b03240d014866686ca110213c0520c1016c57cea887e005b1980b61bee16887d0be90202d9cd98602585f38cf4ba21f00d997d01ba9510f6799861e086f99878210f440f51d3f833,0x44917f016c0c90bf87661b28ae02d81b2844884fbf8757016c0b3e7f4d476602585f716cc6f0b44481cc05b0d2fb4223cf72fb00820223867ecbcc3d2]) (by decide+kernel)
def stopd7_59:=stops 48 [0x8fac5f9418d5d0b29ec5aad6c4b6beca041596c212ae6fe9886db0c69d4c136d6c116a280c967b0f3866e63eb4fc70e9fc636707bb6b0d8abd88052bb188043339a05f62d70cdcd356011f8c056a770c9864f66554de08f59e2014ec7821e77431b7832d422936b189df51c6ce0835bdf3cc110227a6f047a02753d8821b8feb,0x8b864f650625f08497b1019ad]
set_option maxHeartbeats 0 in
theorem stopl7_59:stopL7 stopd7_59:=stopg7 (stoph 233 3055 [0x34ad88246b556c3eeb75aeb946b7f50b7fdd68e03e160e311c4d76affce61611671d3e301f0b6403e0b13409f0d110e4301f0d76b1c09f07cc2320c36c2231379c68eccd6880f86bb460ed8799461e74f2e71a3dadc668c06705bb180f8066964c06c1ad553944d0c204f806c1add069cd12dcd7282cc5d3d5e1578e9fe209a3,0x281174d3683b3b53f811b34ea7430bb0d3e804a03f3a3f804a1d13ccd428b9dae849cd046cd428299219b6885c6a541d5eda71738d4eb54a34063022e39aad069d985d86ad46f3f84f3357a20dae86ae512cc5b8357a08da6bb6897c6b141779c7e6900c64bc23cfaf52e6eb70668d62834a901f037d16b8d668d0fdc5a535aa,1]) (by decide+kernel)
def stopd7_60:=stops 48 [0xa2a080d02031adec91a9d96b53d88082aad8c00dce30a16467b0829a6b634740fea35059dbda6bd3b4d6af6fe645f5ecd468ec48ec0c4b233320663c100b7506006e6da333206602dd3d820db9847599bf4cc3737f88205b982bc3338885b609b38dcc54681e54f608b34ce621bd9a630064b731c8a763094350804f611738ef,2]
set_option maxHeartbeats 0 in
theorem stopl7_60:stopL7 stopd7_60:=stopg7 (stoph 244 3070 [0xe168db016c67aa3861c8e2ee0a09e88dacc14133ba5463b03a74bbe7942880c1a0291e0cea4c12499f506dad4864b1f424933ea0db75a3e9be846a100a407ee7d40291e846a07de9099267d4126631d028b19f51aeb3e757cfe83f002ae1fd0f1837c023810f18d0283da2a89a0d1b011c3485277f7e61489bcb30f59ace3b33,0x65f411893a1fb197d0668a2e66156cde65a9a2e6198500960798d08f2059870ed571104cca82afcf99d071facd9a6eb0e99a25699bd00a433ce2a5e02901d019cd2e49bcedcbcc695b0504b6e3d13c934c0a099cd0f80732775a90da0a099cd73086e2739849b50c37133aa1405209e9d21b88e9c6df9621e77431e01d01ef30,0x32da5712bc34386cc313038532ea0808e73dbf709b342218a6a]) (by decide+kernel)
def stopd7_61:=stops 48 [0x6b62172300c545f040b7a18127e1e167a9bf626f402f96c0af11eb3e84759d986b6ff9040b7b057b26f254f4f67140e960dcc606bda6ed3b4dca15353d8475033b2a5a7b30d6dff20815f68015ede47d2b9a6dd3b4daa26cd10ca82a4a18dbda6c53b333906006e718991333d885030cd32d886080d837961a94c0910068ff3,0x1edb0aa2c0db8]
set_option maxHeartbeats 0 in
theorem stopl7_61:stopL7 stopd7_61:=stopg7 (stoph 234 2270 [0x40d117823c01fab861d5cd01d8116423bc67743359c3f40c0e0387e811dc6a1c22b15cbdd359b30340f9ebe70e476824881661c323b00e3f597b8090011d618183b6c3e0d11d45b0c7a3dbb51c0b00d303077cfc1b7daa2394c5e88e315cd76efa1f3841b7e870a106dbbfa5e87fc181623898c0598611fbb9a21c846c04703,0xc3cc37611cce86ec121c730982c0110066098607060204f2faf5982a18284ffd9a60a93f34c141d87a9a254847f8e982453843d00c130d3044a70e1e8047f11e60801fc6da20f847e0cc386213847d8cc311f055d3048b7e11f023e866608860801889a2a0239e66677113423e40e8fada6303cb61c7edd6688ea11e62b870c3,0x11b024486660d14e1306411a0244467570c4650c182c5f8023284881cdd982e17c004382090f29]) (by decide+kernel)
def stopd7_62:=stops 48 [0x6d65b12fc015bd77687ba5fc2cac0ccb048aa000c56e60bd276604cc633b829d830196c029d8301aec3fcc296c2bcafb7f98805eb3d829d416918ce62069acf60a760ca4c0364f988003053e039280d728c4169062a7b0ba9082b6afad11bd3f844c1aedec2a6013f686029fc1aec0b4e467b0a988616bd1f8c3ae6000984fdb,0x10c38a0ddb0]
set_option maxHeartbeats 0 in
theorem stopl7_62:stopL7 stopd7_62:=stopg7 (stoph 267 3041 [0x9ee11288b1a251163d078ed770fc8d4bf32c60fc8b22b998480630fc4b26ade610e6121cfded112cb2aadf308716e4b2ead984004c2305942cca098442bf330843080160cb368c1f39871f9c76cc1d233018d76e6041ac4fd0c1c036cc090c1e353074f4c1c15b7cc9e347f4bf20db03f859d460d8120cbf104702ceae65e843,0x58185607a9842031a57b56ed18660d861515f55b8c0530c290c1863097ea1850075fd5b210a4afea30f32fd0b08ae5815ce30bc808760d09641a1cc261dc4262c2a3030309cb613079058756c21abb3e76fdc2ae611861080c696256a60f168437757e66884458b41cc27036cc0a0c2603d82c6a3094b610e6128611060f828a,0xbe34c310317c2e78272157507086ccc3002cf587addd6f55c505e47a5fb95dd731f3c30a8d4830bc803f837330bc0c4662bbab61843d12bcab63e701bb2fd830840c4350c2e11cc1798eea21a95ed7309185a18]) (by decide+kernel)
def stopd7_63:=stops 48 [0xdc7c68fcc142af60a57080a76b049b3b055b463d828ce3798a110b3d824d9db4051b3dbe081968fdcc7ce8b5198df1404255ec45a708feb6ca069d9ec3cede411ec04eabd88b4d100d3b35da13cb7946697b180179842e320ca65ec23acecc35b057800859f796f787b23488676ded4f62142fd34d6d0fa887b2f61bb0058feb,0xa37b052b1fd641a302c960b1d9eda040]
set_option maxHeartbeats 0 in
theorem stopl7_63:stopL7 stopd7_63:=stopg7 (stoph 231 2360 [0xe61b784a31a870e93412514347e61c0130dcf12881b68494307e11f986c04be4a106c24a09acc350261a1e25006f927e1a6879c443093e0530cc4703f830c8318621baec940f681f01449e86ed141b78111d82e7a843fb0fd84c30368a0e7e1986604d368e69864066f5ffa4a20e10c847419870887c1bb0d077f10f820e10b3,0xc30fce64b01ec38118188a1884188277c95f16aa90a8c440330f8b661d80828621804604af1215020a187a011812ba01187b0cc42095c3d873104256c0a1c30f00e620061f92987c187a1878179600dc6b5f987612b21a6c9573d872554f60460cc30e6e4a9861d019870186a6a0f684a4061c81f3251c0fb14c370c3415f6b,0xf392d407d312812c425a434c4923e13120ce68c47031633a2f308f92d0050e12921a1fd259c3496404470c400116021cc463c4b18110]) (by decide+kernel)
def stopd7_64:=stops 48 [0x1c34ee60836f611d676fdb30dec15e29bcba0c7b0212cf621a2869d6c632cf22014aed62016f64036f208f602759ecb3821c38d1060ed630714cf221851841410e14681264051f9db7cd3d8861a6b671bd94604385053ad824c156c7688167b20343147ed6f1a0b258e858ec10c34dec206dcc442bedfe6d014200ffb]
set_option maxHeartbeats 0 in
theorem stopl7_64:stopL7 stopd7_64:=stopg7 (stoph 290 2411 [0xe269862b8ff987e18b018ae1b315897c4bd9ef98497a03fbc7c1162fe91222386863f0822c04c520c4f097404030ddb683bf8440312a7c104583662a8628862711f25cc098a87a62991f20906629062886cc480973a041431400c83820a189e189c5b02303134972833128311c03d0204144295ca999a02303130312c0fd96b,0x1cbe1267cf731b494c6c099e007c0c610c6b0be12674f70cc6a099c3dc331a4d67f1f31a0319c319831884cc640c610c650c620c64136b68c630c620c61133180317c4c06d3dcc5e0c3f0398b0261c0630c57130fee61e069b31743170318b65fc4d9112439a69b09b342ff877f134c4690e698b418b212fc09b218b00725f4,0x83f6198e618e418e218d417b013666655ec3cfd037c0c32015f1364079fdf987d26d0945035c9f9bec4ef3d310c31a42f5c26c43733a0c9b03d8118064d5804c863283f34398e0789aa007a0c640c6f024d4803181f397ba4fc26371e0dbc269cf7cc2a86de134c7be61d4bdc27e69346013018c604be1fbe1b784d1004c0631,0x26dcf66864db1ee5083da7bbe1f326d0cc6]) (by decide+kernel)
def stopd7_65:=stops 48 [0x671a20c1dac60fa19e5e8486e76d343b5b7fd7d902cbb2d823d809d57b101776eb205736e65ab4edbfa9ec2ee2796792d5abb2045f6e6dfb476df9508fdbeecb63996e53828ed2c659b6391831b6e68ef4f620ae2d6dbea9ec411ad9ac48edec36a29bcb610eb3d88053b8f821f98c00c78218023302018a28f86c29b0028ffb,0x47b013acf659c1041dac3c6cd4cf]
set_option maxHeartbeats 0 in
theorem stopl7_65:stopL7 stopd7_65:=stopg7 (stoph 252 3166 [0x7040c7c0c7b0307b431a02f70c802885623e117131e831e40cc753da69da014c319ce61202b5f53d41fdca710c398f053f423c18750f880e060cb20c8077cc763531dc2788f0106de1c5623e097117d8b6131d831d4a7ebc1212aa0a27ea03986331cc21cc743d2436f2a1a0883618de18d65b27883661f5cfc1a8ebc20d841,0x2fab990a5054644012f990e19080e1250746430642864201fbacd9a64186eb34d12a0a1283b3f6641011ffbe70bff4c207f06408632001888188c0c6220264081188c099000697a0fbea63f93f098da10b54c5022c7a63f14cd18fa7bd98ec18e85395ef9841ed0c7303200c700c6e0c6c3da7bff134ed03da61d43eb01147c5,0x273a026032382f9a64a03e093a50a1c0980c8d0be19debdcc930d99244f14680f8191817c33cd07f610413d547cf75ec332449f2bdc3324037d99141906191e191c191a191800ea7a480e807f6644864593fd1914070a1c3224343f4d012c3218a068d9a1]) (by decide+kernel)
def stopd7_66:=stops 48 [0xab2c443823d82055957b084b6b053b1fe60bd00c8c4700b05b2bec13a08f55b7f982f582d96f665566b047b6588053b8f821f1b70c00e4660314c089b443237588047aad8c00dce30886467b0479a65b04eabd880f1bb5859d9ec13aed669cd471d8c106cd6c03c6ec6fcb30a2044f66b2808f65b084b358828b96400079cffb,0x40545bdb8153b701a0]
set_option maxHeartbeats 0 in
theorem stopl7_66:stopL7 stopd7_66:=stopg7 (stoph 285 3221 [0x9f0dcc07c29ba1f08347c6070d04eb29ca1f0437994bee697d98a98539432181012ce6cc3674ed1bef1fe618454a29ea34d1524a7e831520a828574d01f00c6268a8e5435e6619b9c98aea0360a7eb9d6269864216243027c340d82a0a0809673896e543432086f9dc53d2a5a08c599a29d953573f88334aea0899054d45ee5f,0xad5787e867252744526b3012c0fd23626681ce27dcbe12662ac94c5044221214dd3374d1560a72807c0251101f0027cc898aba2b2a9ca01f01f5c027c209369372d13ad2180f818225557301f0a6e86251027c0a3b331a59500f8539460c335be6427594e507995346896653b5cc25ce52080f8104598848537411897c807c00,0x19f5055ec26cda3e809808be1012c2a3a83868faf7363e1e715bca4a95cd1094a4e89e1c33902ae19c871355c86a016c0ce4a52821166ae1e77f21a856c295a08c55f9ea2b4810e910f9133408130104598aca527411897c3390]) (by decide+kernel)
def stopd7_67:=stops 48 [0xc8cc062981136846475b4e1b3d9c34ea60836b611d67661adbfe4102beca02bd9e413aaf620632eb6e075f6507d2ce6319188b3c9a3d5d9432bb731f5a7638741185809d67b1051d6cb661e76791f5abb2838767b7c1031d8c212cd620a3a5879c14acf68895e62015b6505aeded3564ec6006e71899015acf620c1930068fdb,0x84b83df6cb100a771f043d3761801]
set_option maxHeartbeats 0 in
theorem stopl7_67:stopL7 stopd7_67:=stopg7 (stoph 250 2603 [0x32dc3254e732d8026032d0e7080f41966196a0fcd32d032cc1ff39a60bcc32c4e7066828f00bcce665906370180f803341476733458b0a390de709962795c5850a380df732c00fa828dc0f3b55c22c0851b051a8680c6075865198288b4195c013e1aeda656818af214647336d995807dedf8caf0cae3cae115d4215c4257343,0xcccc205aa0a493c1e6660821e052401e66601cccbf3980f4197c197a045a0036f1668291c570f9c5980a4605340763c1ab86087380ec1be11b429100bbce6f387f01978070fe0290c018c0e6845673996e19762bf399743a3f34cbb0cba39cd32d409a6f38866147c07d68fa86421b31972181a197007ccbe6e5fd06eb30d8f7,0x39c5b50a4f07e6f38b68149c1a699820b66149a00ec05d57331c3318e701d803f832c432582930046ce7996b18a34cc50cc40c700c3803046c4731aae66186611cc11b0a4b0cc00265f88eafcfe046c292874357661b7]) (by decide+kernel)
def stopd7_68:=stops 48 [0x13adec33b919e42a6aec40c059ec6020db996bd1d8c6a62176089581fd603158389518203b2d8205b90c0a3b0f0b3911ea815e2db6f223d4f611d67661adbfe4102dec15e0b167938c60dad126c448845d838c601956f6e0d4ec6729ec21246166b446b7b05eaf3282d967b04e8f7d9adc16ced116dcdff255b5f651c1200ff9,0xa9a763954180a7b053b06373112b0]
set_option maxHeartbeats 0 in
theorem stopl7_68:stopL7 stopd7_68:=stopg7 (stoph 249 2642 [0x221b0c4520a7900630c1003f8d144c29c80c04b1999a00450c0a711986538068130199e47cbedf6666705378694d87b872999a14d65bc30e6660217808b06cccb0c6078665019bc7ca69042f0dd7ce2e6852c06648694ae00c6044420a5603ce2e18031813324e716f8295434de711002379cde70ff433200e1fe8403181cde7,0x1e666d066c832286398199b019300704154c7398e47a1e7ce5528cc4880cd00d3068335c0d5cc190cc60d3358121c2a900abf399ac192e330dd84733a60c01bb05519ccc710cd50cd403f666981e7f63229ce1334432f03010d7accd20cd233ba9f9b3f0f52a8814644039f866f394f43a2420668069824199a0666882290698,0x1eb47d423f2ffa603060401ce6b5fb0e66e01338c32fc327830782aa81138337c373336c086ce19bc06d99c41936183c013019ba19c204ce03984cdf0cde0cdd39997c193a19b819b673089141550730c1fc0cd80cc60c9a0de9832060fe05538]) (by decide+kernel)
def stopd7_69:=stops 48 [0x9ec40ddd805eb0b6acecc099b067ece661d4c17ae7668404cdbcc63047667b0b2b014ec19194053b06006e71844a80817fb3dbfcc13a318102d94fb000a76e609d062a3d99ad9dbfe42eabec415b5bc91bd3d8c6e622560274226c08237b3d829d8ff318dec2260c7679153b3b7f9872d7d880bcb019d1800f9cc8da4206f6fb,0x24744ab7b2d8a7656f5cc7ba]
set_option maxHeartbeats 0 in
theorem stopl7_69:stopL7 stopd7_69:=stopg7 (stoph 278 1606 [0xbe61ccee0ca80ceb113af70998234348e674d6868ab10c740cea0399da5aee610867608cd156019d6730985c04cea0c2d268a33a4e610e6161345155c07df9985604cc00c9f35e6199d05b3384338833a0e61f6699cc072ab47ce8ce703cfd8667001339c083ee1a60c1f70aab0384330471f3aba3398339433900884ce40241,0xf314cf60abe3980a619ea04cf40255e9ccabc3dc308002aece7ec3145157218ee1846079c55455c063b067981e66610650061191b5156e18ea0753ad5283ccab619aa34399e03b956a73c5b4657004f86da67901a11455a1ccdb66788676010e67906789e2accf70cc5464e0699e019de2bf398a8ab20cee009f02cc357770d,0x333cc33b4a528ac9026718ae663004f80c6860c802596ea61080c685631ce3ed063d067e818a181fc18333683364331432c8328830a833f42b1408002b10a9eb98f900e380663e061c8100067e067d9ef53d757463d067d0184001988194219f219f0044ac30331ec1886561179519ee23fb37395d08000e61a2afc099ec7357,0x15a207df598fe15a0529402d96b]) (by decide+kernel)
def stopd7_70:=stops 48 [0xc52063a85690cbec41165138e056b5fc1ae7d82dc18e8fe3db606dd6d861c4a8c098d17c30208153d30b6dff218102c8f805ba64052d070a9ec18669ad880d7b246a765ad41fbaf66a30c8ec61026f225fa4bd9a241168fc62ff497b7df300c944e287ff5d9889718bbb85c7f184dd5ddc2a0e132193831d0212568e110e0f7f,0x6127189c5470ca036502060a]
set_option maxHeartbeats 0 in
theorem stopl7_70:stopL7 stopd7_70:=stopg7 (stoph 157 2778 [0x96f7470ddb3b060c7a6028cc3060ae60cff00882db333f83010279711202a776227867f002514e1c44f0b50fe16282f5dc47e09dc3f73fa23e841c36715fc2760251688f415ff9cddb0f386601827a04cc305083008b61dbd99c6298026aee1fbcb6707667e97fe7be7667eeaee5ff1efcec41001ef1862b2051861c30bbf7f7,0x6c3bf88a215d479dc3e7ee02416b5fc2ccdcc0700481dc5b10ae93db6ee197dfc4990ae829dd893015ce1a0033f4267f]) (by decide+kernel)
def stopd7_71:=stops 48 [0x3b919e42a6218ecad6a05b831d81056b67b180836e65af4763896101d82636080cc35b131a7b040b721814761e1057a9c8c6640cc0805ba80836185b6ff904d8205bdb884323b0f2a022c16e8f62a334cb619360545bd9a259da4e4116dedc3e9db874830331e0805ba80836f6fdb300c967b1c888676e1b4f620c3090c68fdb,0x22cb7b0bc865e6212329ec2a69d8e55138e9ec3]
set_option maxHeartbeats 0 in
theorem stopl7_71:stopL7 stopd7_71:=stopg7 (stoph 143 3329 [0x57fe70c1882e87fb398767ecb844ffa13d083299828420141876d01a1424836affcc50820ea1404a0142031074842afecf9edf388461028408464215a82847a2e2908d3bdb170884a9dfd170484e8202500238eeaeef0a507f6ee6ed87de5088680d3b8c59dffde5bfbbfb179dffd40e99fba3f3bfb34128d91804a0afe10128,0x2b7f0866eee1cb99fd40240ee10120bff3f7143c82ab98611bf87df3b30fdf3860c41745cc8fea67e88ac415]) (by decide+kernel)
def stopd7_72:=stops 48 [0x155f44e8ff081b29ef204155f7168fe397082abee2b01d5b8a53f8c5de92f79111365a82a281a3a07f57f4e5859d3eba4e4859d9fb41ffa819e1673e7b2c19a553eb89f521ff28430f99f704153dea147a7718bfd24078af609f57f704357b712871180f85030e55d4fe5b147631823b3031bd844c18ecf22a75762039618ffb,0x245c6a8e331fc31a09f57dc621c5e0207ee8fe48d4c68f8fc604]
set_option maxHeartbeats 0 in
theorem stopl7_72:stopL7 stopd7_72:=stopg7 (stoph 146 3334 [0x986e088a863f141b3402a30edd98096476e69bee8f4e03e1a86614e87e6a336c4ec5371f9a8d5f618096077ea83d42601fbad637f2824b0d15fdaa7092c0ea312140602376a1c607a0ffd4014efdc8355c180f8071b31629218feea6fbd8375999befd9bf66c62c3f5bc0543ff780e87fee07a0800f70e08ae7ec3ef7f2bf861,0x1b53fb366c24b05866c50ddd80d63d8cffa15187daa3a7120c7de9]) (by decide+kernel)
def stopd7_73:=stops 48 [0xf833c246bede2285024940aa89cd02cb5fc4e64894fae414fd17e5fc246a78489bc7cee24920aa9c5bdc7e3f9584df176a27d3fee07ba3d8555b3848d827378ddc2aac137bdb84753f7d7306fbc4fa18140af4102bfbfa82bde27d0bdaf609f57f72f660362af99a438f438ec7f389c82969dc62bee39061a0c669fb8dc122ff,0x2bb848d3eba29a848d9fba055848daf94153]
set_option maxHeartbeats 0 in
theorem stopl7_73:stopL7 stopd7_73:=stopg7 (stoph 216 3083 [0x6f077d595342c02303c2b503f897b1a1a3b6e1ba78d539a1806ec4de0f2ab583042c1821601d80ad43d28d0b2dc3f42b52de80ec056a1eb4e8110061e916f43d20d0a03577139a1414b80987a1e907ad2bbb50dd608acb04565bfdb7e39bb78b0fbdbb3fb4fd48301380e2c38ede778d1d5ed979d8abc1ef5193b38793b8b09b,0x88868c84f18f924a0300ed4d172c04d8ff89c41cd56701360738a865c0d181c271068b963454b6a68b1181e86b38ebbe72500c61a2a3b163d4e7a759d9d1468a01c6ae74d1a267b9a241a201a22064e8f1aae0dd3461811a6b34403ae80632d6f343c771da3b060261aabb380983ace2c4876d1dd43f018cb53d9e33438a7762,0x8ede68c06]) (by decide+kernel)
def stopd7_74:=stops 48 [0x18134cf5caa081402bc59e8fa181040b23e3d306fbfe83a41029fc546af9c460778c0d18abdb94c7f179827d5f7288fe605e6afb93c140c3934392c7f72483dd1fbc452a7f165892537bc451a7f0479be155dc9edd023d6f855772fb788c34fe1551f1a6f723a7e23f57dff4ac6bfb915e27d0aa95dd0e43788165a0f8c246ff,0x8a957c2f2abb96d1f6d39a97dcb240763e395472b9be608ce8fe]
set_option maxHeartbeats 0 in
theorem stopl7_74:stopL7 stopd7_74:=stopg7 (stoph 188 3348 [0x7b7b5bd6da0b41809c53c38e9e1d9fd77295ddab85a61dda3474b0613001ddea0f5b2bd99c65fa7ababe36603205f168877eade3b5a36603205f66ed5e07e81c4bc1c31d6c3f347434700dd8b363c156b087a5bd10f478aadcd1a03103cb7a207868d81abbbd103c78e95dda86eb145d0e379283fb9a2c1aed4d1a1e5a77bdb2,0x9120598912371404416c3e843ee9c08803b7676e1f61cfdfd273443a0b2501a347c27013440a846e1d1a66188405b40e8301401080347c720942100e95380481dcd1e1de38d9b316b474eac68f16bbc76fc7362e9fdededd3875a]) (by decide+kernel)
def stopd7_75:=stops 48 [0x18ea05444969f4106438f056a3f0eda0c751ce288af4737abee6d47c62af4813eafa2b47fc809f57dcd63fe40e9a7b78206373455a644084a39a57b749cf194b3b733a345ec61efbb227f18bbd2147a7f0eda0c7503328f0676609051cca814b4731abefae0bd4730a03651d119d8e5f0dbb1cba460396df]
set_option maxHeartbeats 0 in
theorem stopl7_75:stopL7 stopd7_75:=stopg7 (stoph 201 3283 [0x1e709262db41879fb0c22490b75330c266d05c52df40441ec37666c8b8553fbdbfae98490171a0f30fd0220f7343f4b9a12385ca99874fef6f6e9c362ea82b7173a3480b70fd0adcb7a5d5056e2e94ae04401fbdbb3fa5dd08342eb4cc334002f283ec39881a3302200d1c0c40d1d843ec0221c00419edbf3a70220144008483,0x11d3d9871d3dd189563312ac58ea30fb080c81bb7e39b592adf8e6c2f1165a8ed86ce894833129059aa30f359ea310a07777b01900f3b7f61ce4a33b08e05a2a3080ce0635a6849f39c7ee334840d3d9e3b78b0a73f8c587d5ae85a39ad80f83b08e05b2a3f7f00b60a4246273]) (by decide+kernel)
def stopd7_76:=stops 48 [0xa1a5afa5a740bcaee5a54204e45ec6963f820d062035d290bf0a9867721f1e829d060e553ba7541968f6e7f2d19a3e1eb9f4a11d9a194995c40c1537ee0cc87cae2118e8be48b49db1cf6bdba4e98ff59db64e883c47fa7c7b1148b727cbe17b73ca7b181db4eee77041a3f1831d4ee1db0f1a3d900489c3e6773a916ddce6df,0xd3a8ff6275c88e811fc26689d75f4d368fee0bdc888b71fcd4f911]
set_option maxHeartbeats 0 in
theorem stopl7_76:stopL7 stopd7_76:=stopg7 (stoph 136 2929 [0x6c260f02eaa86ae60e98e1f309a0c2a67002edc21db069296e76c5fb0e2b51ec3ee313c897843b60b822df9c666f96ddccc1c2dc7ced81061a4a73b61c3b7e76eee3b717ccb7539fb8aac16e85b3490081101a487b9a461a447309a44599cdf78ffb343cfc3822c1b8ffb0fcedfe897a173b47ce3b73730b38c5b336c6fdd98b,0xf61fdc76e1f7f00b6737ff6fec3983c4bed6f]) (by decide+kernel)
def stopd7_77:=stops 48 [0x7b27980c1a6a291aad116a116605bb4ecbfbf982f692344632a434d4f60a7418bb85a41b29ec60c150e892fee871148f8ffb1044c60a9f461aa53b87250b52bd836418e9fc6961134fa30854f491fba14bfa484c202f237b3ee6d15d4ff185a5408464a06102502123e9ecb4e8179a4bbba0c033a0d94fe1c942d4af69d9c8fd,0x14b42bc832d3d82f414ebb93d47f0b48725]
set_option maxHeartbeats 0 in
theorem stopl7_77:stopL7 stopd7_77:=stopg7 (stoph 203 1824 [0xb8c2db4614485c596d950a2434b00f334a034ac8c2890b8a02af38cd290c1f21cab46d0517125b8fcef2951710731f74761c66950d1d170e1a5273bf9a50066920044061211fb87cc318be62e3f610f2f0e19410f0d271dc3761339c09a4e05dc3bf84daa099cc04399ca58d2603349809b54edddd843b105dc3f76c3ec387,0xc1d172c73b46698069601dade334bc572e54bb28d2e2dc76309cbba8b942376ebbe95cd2e1d875bbe8b9303984c172447785583758c250c1f191a76bef60dc0240af9dced7ad1720465c791ded5cc2e6629c0241e7171c460241eb6c69a5a3b308408580171a5b68c2695061086940ec2c]) (by decide+kernel)
def stopd7_78:=stops 43 [0x6210e49f35876d063a0a74ee309ee9fc2ca1994091418a9eccd69fbfe85d4ff1856d4fa16540cca0915018abf96d7b27d7426deccfdd16430d5a9ec33280c53fc26633f4fa8b9189fb45675ddfcc4ea430b768ee63b32f89b462bf742061ab4f80e4af66ab5fc4eabd96ed7f0cc9f60cbec9fc14e42413dc6276d3f89041aefb,0x1f2adb10]
set_option maxHeartbeats 0 in
theorem stopl7_78:stopL7 stopd7_78:=stopg7 (stoph 211 3375 [0x6fc1fb58913b94a195970909688ddef6fb10c6461df98ea7061fb5263a83c86e52e0d8ea0b24b618cd6c2c918fa306331aec2c8190a8c36dd85903235189e20b0ba4b255cfdc6ed21127464ea3e610fac6ca50936738c4e9022d38cad079c688506cb507a84c2d20cbd5b0f3309a03315cc30c61f794370b3c333569a4ece241,0x4757f05d1724616804b022e40c35585c4187a8ddedc3fa85531154fef286e16f0626b98fc63b08868c51098e3135cc7e103768550691521741c885cca30d22e022042a8391189ae63ef91b923ee1a1741a194c55072eaece2c5d044a0c5dc3746c656aef3f2b1b4e143910a3]) (by decide+kernel)
def stop_d_7:=((((((stopd7_0++stopd7_1)++(stopd7_2++stopd7_3))++((stopd7_4++stopd7_5)++(stopd7_6++(stopd7_7++stopd7_8))))++(((stopd7_9++stopd7_10)++(stopd7_11++(stopd7_12++stopd7_13)))++((stopd7_14++stopd7_15)++(stopd7_16++(stopd7_17++stopd7_18)))))++((((stopd7_19++stopd7_20)++(stopd7_21++(stopd7_22++stopd7_23)))++((stopd7_24++stopd7_25)++(stopd7_26++(stopd7_27++stopd7_28))))++(((stopd7_29++stopd7_30)++(stopd7_31++(stopd7_32++stopd7_33)))++((stopd7_34++stopd7_35)++(stopd7_36++(stopd7_37++stopd7_38))))))++(((((stopd7_39++stopd7_40)++(stopd7_41++(stopd7_42++stopd7_43)))++((stopd7_44++stopd7_45)++(stopd7_46++(stopd7_47++stopd7_48))))++(((stopd7_49++stopd7_50)++(stopd7_51++(stopd7_52++stopd7_53)))++((stopd7_54++stopd7_55)++(stopd7_56++(stopd7_57++stopd7_58)))))++((((stopd7_59++stopd7_60)++(stopd7_61++(stopd7_62++stopd7_63)))++((stopd7_64++stopd7_65)++(stopd7_66++(stopd7_67++stopd7_68))))++(((stopd7_69++stopd7_70)++(stopd7_71++(stopd7_72++stopd7_73)))++((stopd7_74++stopd7_75)++(stopd7_76++(stopd7_77++stopd7_78)))))))
theorem stop_l_7:stopL7 stop_d_7:=(LA (LA (LA (LA (LA (LA stopl7_0 stopl7_1) (LA stopl7_2 stopl7_3)) (LA (LA stopl7_4 stopl7_5) (LA stopl7_6 (LA stopl7_7 stopl7_8)))) (LA (LA (LA stopl7_9 stopl7_10) (LA stopl7_11 (LA stopl7_12 stopl7_13))) (LA (LA stopl7_14 stopl7_15) (LA stopl7_16 (LA stopl7_17 stopl7_18))))) (LA (LA (LA (LA stopl7_19 stopl7_20) (LA stopl7_21 (LA stopl7_22 stopl7_23))) (LA (LA stopl7_24 stopl7_25) (LA stopl7_26 (LA stopl7_27 stopl7_28)))) (LA (LA (LA stopl7_29 stopl7_30) (LA stopl7_31 (LA stopl7_32 stopl7_33))) (LA (LA stopl7_34 stopl7_35) (LA stopl7_36 (LA stopl7_37 stopl7_38)))))) (LA (LA (LA (LA (LA stopl7_39 stopl7_40) (LA stopl7_41 (LA stopl7_42 stopl7_43))) (LA (LA stopl7_44 stopl7_45) (LA stopl7_46 (LA stopl7_47 stopl7_48)))) (LA (LA (LA stopl7_49 stopl7_50) (LA stopl7_51 (LA stopl7_52 stopl7_53))) (LA (LA stopl7_54 stopl7_55) (LA stopl7_56 (LA stopl7_57 stopl7_58))))) (LA (LA (LA (LA stopl7_59 stopl7_60) (LA stopl7_61 (LA stopl7_62 stopl7_63))) (LA (LA stopl7_64 stopl7_65) (LA stopl7_66 (LA stopl7_67 stopl7_68)))) (LA (LA (LA stopl7_69 stopl7_70) (LA stopl7_71 (LA stopl7_72 stopl7_73))) (LA (LA stopl7_74 stopl7_75) (LA stopl7_76 (LA stopl7_77 stopl7_78)))))))
def stop_x_7:=toC256 stop_d_7
abbrev stopL8:=LevelN true stop_T 8
theorem stopg8 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 7 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_7 Wp hs=true):stopL8 Wp:=levelStep_fast (nx:=stop_x_7) hs stop_cfg stop_l_7 rfl h
def stopd8_0:=stops 48 [0x8d708d50108692e107add1e8d087d0e2725fc32005ec107ad1f887d727f06a87ad1f964108690e2305fdfcc02f6093f941115ed1a611a208cf088a19b4342a95fc320c6d7b06a84451f8aa4973a353f8356a23f2c8210d21c4607f842c32f64691f8bf406ec3f885cc08882e501e95cfb]
set_option maxHeartbeats 0 in
theorem stopl8_0:stopL8 stopd8_0:=stopg8 (stoph 294 1487 [0xfd7975453d72cd80692d9f034810348134cbed4f54dbb2298b5f1c49dc1a409d1933089788a423ed7141a409ccfdbb5fdee62e20e39a1f20c5f7f9239ed2bc72700d2582678c76fb1a0349ec5cc757060540403499f66bc56202702907e3c223133c4dfdfe572979d2cbc0692c5e7030259dcb8d0110d63234b3e7104225ef37,0xe8a51f8d76c69780ab3c6d39c562281564b297d9570a6ac623e0c0ab2624620138d5c6d3c8045357464aeae01102d7cccbd9cd65df1aa954933d736a18ebf665b99815604404e0bc9120c5f11c5225cddb4668a91b1b0dc1f58fc69d9b959792c5dad3fc75707904cc48eba8914f8a5f90f90be04cc18ebf5bd22b195e3710e1,0x171b1b36975156c]) (by decide+kernel)
def stopd8_1:=stops 48 [0x3927e190013b74db1d32c2cc10c4efb13bac34cb8cbcc38ce4c606fc1aab831f1d9c4e4bf862deaf68dd1fba5c3a540fbc7f106f8485d268d0fb57f34af9c4e4bf86400bd82090a3f1f7a7f101216be3ed1feb8d35f06a84851fae748a0421a4b8871392fe18616bda36c7e8d9033d7f]
set_option maxHeartbeats 0 in
theorem stopl8_1:stopL8 stopd8_1:=stopg8 (stoph 355 1547 [0x437e24729722c9c9dd85044deae8dc6bb17dc850c5ce85d839a144580d2667471b79aabac124729722cdf7b753dd8baff14633fab019c0394b1ad18cdbfec6bc4dd83aff7b271af10fee9f11d5d191b0394d7f9dfdd3c1a41d118d526717daf8f08946226eae52f3b557c7a3101ca58bce14d96722fbb3a2ea18348070898bce,0x5f66809c47f99fbe3a3b38d50ed2d99abe77b7ab68d9c7847cae52f3ade665ef02ac91889b7137af81451b01ca741446b7923110f3f5717460e696f039a0c49517648872839a5c5c6c0692df616cf654d58bb888741ac8ca6d5f3ad64767d4c5667165616efe23166567f7bbca2469d4c4d52034840848cf29bed7b9a48eb042,0x177f52ebf8a58ff6b94a8fed77ff3fc0740e2f6ef6e15df8feeef28ba433f2f380a81d6f30935de9fba7fe35dec5eae8ca5545d7cef3f37aba3254804e3]) (by decide+kernel)
def stopd8_2:=stops 48 [0x60198ea341660861a61c63000cf7f980df6166086051d80e561a65c65e61c67263067e19408033b0b5a7f1091af855d3f9a5be91400182dec716b90bfa1813f806f60892e3e7a8e10fe02037b076ae475082e137a3a7c3f8894c0fcae421b8f6e9d41089df44eea1a4b840d538bf]
set_option maxHeartbeats 0 in
theorem stopl8_2:stopL8 stopd8_2:=stopg8 (stoph 233 1589 [0xc0effa83ca9b818a05eae8c95d53080837aba325729ea1109293809c0b1e6e994a2ea0a70714c11325549949ac9ae9e7eb4fb9def1ed4fdcf53fb5c6cfed9fb318a7dcec8453e027129b0f947c23ae7e312717a53f766f4fb88de9f707c9c518467a68275938b3312ad59c73e38aa9109fd5ba3f0a8a5f6bf8d08f91f5fcce5e,0xacbc99cdf5f6cfe77ef0242cf5964b41f27629795c8871723a409472a69f02123049b75379260db6f62936fa7327c1f6cf813a53e760a70408485acbdde4f8d20fd1a712cf4e070c710a9ac41731c7f5a98f98a24dcb6d01500a0c98b926e37260f]) (by decide+kernel)
def stopd8_3:=stops 48 [0x45f829400f8ec4ae7902554fe0a50e3e7a7571fdf7f34a475887f05419e838e52beeaf1fe5033d7b75680ef5720d7c02014ec7431bf832d42292e3ef6d19c4843aad1fcb1a6be315417ba7f117171f5f1b28123d723aa4010685bf5c833691c753a7f7df5c09f47528fe11d4fdf7cc2fe0af5cbea38c3f9660861a32e0c70ffb,0x12ba07e]
set_option maxHeartbeats 0 in
theorem stopl8_3:stopL8 stopd8_3:=stopg8 (stoph 280 1571 [0x43343e325003218a50c680c5e7be8a14c6287c0642c1b79b60834807c651065d25808a474821c0cb80cb61a32b0328008703240167f45563168087032d16196401145a9772121f4dd7c3238ce2821c2bd5d674d67f464f13f2c04524a63e5808a01560c9c7b37762811e0c665ffdced1894f8ca48cb00cae045b793bf7b67f3b,0x48d008a4aa8ca86bea46864c2370a31c08e09083150ce6d268a9d5cec3146631daa029831b9cec11990198cb7838eed9aa33101569b47cc6521d198455cef33fabc797ba6e618fd8cc0043e1f36df68fd9baba30114f61197cb465f065e03f6f96c69b01140fb38c6a6383065b1cd77e76b60fbd5c2e9ef12812e0fdd3e824b2,0x4b19a8d774bafcf4e58cd23866812da56deec33392fb0cce010257eceb00ca7aeb00ca5806006661370ccc3a577bd5c2c66006550045066506641dc3ee8fcecec22c7]) (by decide+kernel)
def stopd8_4:=stops 48 [0xc1424900ff05182e57b3ac80c948e081bea3b0c7f940f15edd823f85ed7b0419ff2813eafbafc7fdcbdbef989483751fe502053e964b8af9c12aa041095cd2382572bda3af43aec042fe692e25e4601f95ddd721d6e1d6a1d661fc44a6095504ae81f941461094c2878800a57b11294084aabf]
set_option maxHeartbeats 0 in
theorem stopl8_4:stopL8 stopd8_4:=stopg8 (stoph 184 1642 [0x410da45b7773b64a79db6fef6514ac1db80c87ac4658fa5cece9963efb6b00a07b6db4f6b6d6daa26536ed15aeb5b1d9d2b7a56ec5ce5fffb732fd976b5df62755e295b2884b992c7c3168cc4a26846da8badf38c47d2b8da2a44a224e91b4f994bc697d63937bb5a148dfeb7b4a68dbf3290720c5fd28a71f4ffdac6256e712,0x29890cde529bc3c64864e70653d256db33c49e3717064d1e771b42]) (by decide+kernel)
def stopd8_5:=stops 48 [0x692e21c4e45f865c023b108695f389c97f00bd820bea7e5110d0f2d0421a4b88221476283ad0142071392fe017b049fa442490081d60b34164108697f7f738bff25dd8028d1c05195f51a2389028cce68e028c4428d0aad11d2bf805ec127e90146ff]
set_option maxHeartbeats 0 in
theorem stopl8_5:stopL8 stopd8_5:=stopg8 (stoph 478 1678 [0x9bfdb69eefe88613c86522c57784f2580441d57ac7d77c6e0c27908548bbf6265318a13c94e6fd0dc0ef167522ef8cde4c5715783bc174ba35783bc53abca307783651844df31578728f216d2a777fa1bb3691bedf9c87b410439c32b41042e3ac386595722809e015064d94a590e28479e5af1e710184712a6f01a4d587a71b,0xefa98fd2f698cbdb72eb45e2688de41907f786a16d3793cad8768a2f85a2b072e61d9231e7a36f44dc0d154ba308b6361db4e7188bbfe21f7f46138ea866f77b8deb1f8d3bbe5b4516efb0a8dfb1abcdf615194b83abe3cad2778b4e9177fa1bae3d132937ffd5aeb5ba21da6cd6f8da14f0692e0e5637dbd1a70e41114dabc3,0xddfd5ad88954aa2fbfa2f5d63159e36fc14512e8edf4236e231d3fdb4adc463cfaac06b01db312c9379f57b8ddf6d1dae28fd2b6234f57fb195b4f778c7da7f1ea5bb677c4663e3d144809c1bdf5df195aef01102f4b39b57a4b3e848e5a598fe7d091c68eb03a003042ce555a98ca5c52d78f963118b963ae07282cbd73e9c4,0x31b4ad27794b6abc932963c932b5ffcfd69958636fc54917465186e9636bad647a7d6d4e2ecaf2085561be24fd256d385563a4685561475da6c265251d28e42c9c9]) (by decide+kernel)
def stopd8_6:=stops 48 [0x372a5ed1d63f84753f7df30bf82bd52fa6750fe598218698718c185180a561065a54c2718047bfcc06fb0b3043028ec072b0d32e32f30e3393182bf04019d85ad3f8848d7c2ae9fcd2df48a000c16f638b4c09fc037b04498f40406f60ed4137afe1634f608166c7a20172c0f4aa4f619710bf]
set_option maxHeartbeats 0 in
theorem stopl8_6:stopL8 stopd8_6:=stopg8 (stoph 373 1764 [0xdda00c24b1bc40538a8a64d54eb4fa7481ca39edaf78e03309fac901a44d6a7e0330e1541a373f04240c6f027e51d27eba4a4a1bbc4fd8493f46cde37783771e1bb4d73f2829c03083768a13653ac39f87d3e5352948dd827d524a5a1bacd66f4fcb569378dd80dd62c480c20dd4465455a495546eac6e7231ba4b6569fd5ba3,0x427c00e80707027c20fa469030405c070e0c0e0a0a382037a80a5838188527f888b94984aa5a4702070102b3004f00611e1a98902a014d82b04c5226375048e0003720dfe04124a37f12ee1bf40e08882e6a5d49318df82a038837d8980c203840df44e4c637c8a8df00dee4bea0d004e37b0027037a837a128de62637902c78,0x145bf0e1c0e1a0e100dea07179fa08a38e267328975625930d36845b7b44ba438a9b7dc44d3c74bbe3c7122d1c44d63881ee9fdb470f033451c281c381bcc0f9fd0c6d75e269b4d3f870d2dfbd01201c3057fbe669d4da713e80900e160e144a38483840af0fde8de4071742a28a381301a63c93e992957f86f127feb427b112,0x5040b378df60be0a082b7a449255e6ff0b3785025bcdd805b1deaf3785020df43a3578e240e384bf5aa471b3d1c440c19406f800882d83282b1c68b364808a7bef86f700880506505638c8edbda708e2027e5fb093eb54b76d4eef1c3cf5a86f6004e0de8e127b0c71807172de7ead378e2c0628e2a0e280e]) (by decide+kernel)
def stopd8_7:=stops 48 [0xed30ed10d0fc50410b74d23b3c7f0c8017b045f8b74f207e20b940c345ba810bfbf9800f4af6ecd0ecb0ec90ec71fc32042d7b041e947e20ff18d865ecae208d603bd54844d018bfbc114951f7b7040dfd1fcb1a6be315417ba7f1171af83c552f65150247afe17b54bda3b4010685bf548382214fefbea813eff]
set_option maxHeartbeats 0 in
theorem stopl8_7:stopL8 stopd8_7:=stopg8 (stoph 265 1747 [0xd1e3f3b63f62847222db01ac1bcde02d96fb47ec58dac47edb1c84f7cc7202d08e007828306e806d52d37f87200de134836b14e38f81ed3784d20dfe383dbe5b5b366f1bf8cf295dbec6ff7c6f1bf4cf6adf677a6f0c6e701832d8e2fd1d871e03f638e82e9ea531fa6f1bf0d0286e611fd91bc3e2ec032002d96fb0b016cb1b,0xc35f0e545872b399823951b9d0e527bdfeb0a6f33d9d29bde412bde6e39489cbaee1472802ed87272d61c9cf7b3893a916391038b83831c555a752ef7b4af6d8e2c6beed28705058c376a28dd22382420dc25b3e932148e4c06efe9ab6dc7e8e4a7d34382118dae224dbec71c84547242c8d36e31c8c3214f31c4cb41d607031,0x6f5bdbed0e6259c3980a8e5e077da1cb8758d03c036c6d8df0e606bc72f3d28e5c6a9ba5d7ecaa7ec0ac8103c09472d072]) (by decide+kernel)
def stopd8_8:=stops 48 [0x1607050217f0cbd821c6a7eef10eef1fc71a5c13c69fbbb41e08180b93e3820869e0b9408775a3ba43b9c01067f82e413eafbb947f7df307f82e4102bebb8c3f880cc770a002fb10cfc33002bb04399ebefe65fc1c60b94be193c2bdbb7c3b743b6c3b640e2fe19002f608bf1868e43b5c172810bf86357af6ed57f]
set_option maxHeartbeats 0 in
theorem stopl8_8:stopL8 stopd8_8:=stopg8 (stoph 132 1842 [0xd43f9b07deeb7ade701e039e241262492761b104f3248aad1083fe02b210bf1e6ab81ff1a3412aad541773e76edd6aa56d6e0ff9ce533a57588203201f94ce0fa560114276cce680a059d6fb1ae37a5cda37fcac6a212b758c7514f9e0408317040652ce0194b3ade37ac5667289c7c910894bec0ac9676d6]) (by decide+kernel)
def stopd8_9:=stops 48 [0x19e5132425fdfec32feff6017f041ed47e679589ff807b51fac77da0421a464881132425fdfec32feff60037ebf8e3c7eef90ef70ef51fcb23f7885fce2305bd92204779a19dd132425fdfec32feff6017f0412547e677589ff804950fc43133770cc7f9805900ff7]
set_option maxHeartbeats 0 in
theorem stopl8_9:stopL8 stopd8_9:=stopg8 (stoph 191 1856 [0x9a009833aa2ea02614f28602614f8f56e8e9e4aebe8f9c631e513718d387a9b973845fe51d654e1c79475caacb2e175f5ac2cbb7cee632b4ae9011a12a18c9d675df808d15b46518604699fd011a011a53edd7d4f74602205e02342689796329011a399e7c51ccb6f8808d25f7c0468e29754e5bb35a08811a789528f5cbaeb,0x7be37231f0c40692df0c4ad297f9c14f5fa08abfe51b2a5a95ba320dd9fc556080118c6de180a00200009a47ab2b3a78dd8]) (by decide+kernel)
def stopd8_10:=stops 48 [0xfbb04019f84f4960edd13ca01314fe08931e88302cd6263e15fc77781a084348710cfa867b464881132424fdeec327ef7600821867d619ed8c98818999099fbeec32bf7ddf000b0f8fce226484bfbfd865fdfec009dd7f2398fde021dfe3f884346f87b5dfaff]
set_option maxHeartbeats 0 in
theorem stopl8_10:stopL8 stopd8_10:=stopg8 (stoph 221 1887 [0x29746ac89a49fe4493cf22292e796732e662ffe7e759673293b2472e786da10150669c83caaffe7b8a596b255d9fdd1ea4e02a097bb8c04d19f501300c11005ba32d5cff089b84753708bff594a1c7eb0fdd9dc7e3abb3b8fdedace872f96d190a4118f189bbb08da3979b9a117f9441203591a1c79475caacb2eb5bc6b0763a,0x22ffd652eaffd7abb574bafa67ad7c1a30e28c2231cb895ab48c790a9068c7988ab912a93fab746ec22792ce47d2552ac8aa5581503b2c9289c4e432a96768964bb8f57916a93b3]) (by decide+kernel)
def stopd8_11:=stops 48 [0x3c1c030eb11e0a1fc430136c045b7b064b0452de4437f64a0c99bd826d0116bf88a53e886f6698c1b982c585180ad6106f629969bc886fe698c1bbb26206266425f6003373058a144056a3a20bfc00a63ab4019f44301a2c09fb193103133211bf7dd825818fbf]
set_option maxHeartbeats 0 in
theorem stopl8_11:stopL8 stopd8_11:=stopg8 (stoph 347 1942 [0x4d3eb665ce628cc4e20290910c1f31725574997bd4cb112ec94dc498bdef01e85e9969e372b60cd1900f42f4cbc06929c0c018245b8317ef01ac629746eca301ac629355fe37bb21636290518a7b29f6b37cbf14bad8a7c196a40c20e8c2b309d62d395065c0134278c04d2347d41a5004c25c18205ba3207f873fc226e4ff37,0xbef74b3cf312892b8bbb53e80f4364cbce4413afc198e25ef201e8689b406939c1081aa79fe3afc1e5dce4721f44e20358c12697f5abd9e4de40a31ce190b715a90518969c49f6b37e475ae4f8cede241bb118c07a1724396d08acf687ef772cf6ff795f4fa180f42e4cb4e5afced9cd1eb93ef01a40c0c217a59cb5f9d947ae,0x1ef08cc56e67f3b9023c7a9bf9bf32288450a4e2f4518a252ff5c4f3fa85398f749b6957cefefbc83fd126fafdfef377675202401caabc945aba118c32f77e8f7296737f3b34647132fb538b8f72977b1966221bab198984ec407a1ba43af9da1688751e8e14d]) (by decide+kernel)
def stopd8_12:=stops 48 [0xcad02c69ec102ccf1f1e8d450c9881bebe059b3d228afa3515fc6568ff61634fe0816638f9e91447f243514fa2f5588f0f0fe2014ec7821f77431420196c782292c3e349e721033f4020d7f08ea7efbe61024ebf82bd7d0eaa03a501ee8f1623c3405aab11e1600d74061a0245623c24020abfbfbea58ff]
set_option maxHeartbeats 0 in
theorem stopl8_12:stopL8 stopd8_12:=stopg8 (stoph 304 1926 [0x70aec3e4067c9f5b0a05341ed8a70484576773b3b4e0e80ad9dc18f6a0f4827e5b6354f2fb4728668c7a31d2f0ed1e58ecee8e5347ef7479076f7fbe5f6f7816a13bc7163e38edd68f56702d42549ee67174e3d1006104e0dde9e5f4f6162c1f429e337bc7a1031e5c1f181f1407d04095635c9769f7fbc7a10ce07d02a7f7b3,0xf9e460f608d20a68c92f132da58f9c4c4b5b41e38a2cc3e681bb1f30729b0631f101eec3381ec07911c18f860f744602983c801c63e581c72fe767497610e001e648dc1c003c78ab3f37a9b7ce76ee3e50ee3d4093078e39d9da630f81912dc60c88acd2bbcedc604583c692829a3ac18f700f4c27e5b5f43e48ce3db83d2808,0x6eaa7e59baa9f97ac7d91c609781f5c54d0140978fac2acdcae3ec00281ab87d5031f5c7587d607d50dd47412f03ea12fb0fa62a9f966faf547d213f2f58fa227f58fa801020fa657c7d207d11d6f547405a8adc2fc3e583e5168c14d01ec07c929dd8f340fa00]) (by decide+kernel)
def stopd8_13:=stops 48 [0x127691092f6217f4090819ebd961c16147f049fa44240cf4fe217b049da442432d5edc10581402ce9223e404dec900b307ba3c4c1009bd3f82cde2774c3514035d1b030c16698f88f7002cc31a98f8f111fc6564210cfe89e95ec42fe8121058d7b33f84f487f100b360d4504de8059a667e32b27bb0416347e26f3cff]
set_option maxHeartbeats 0 in
theorem stopl8_13:stopL8 stopd8_13:=stopg8 (stoph 278 2009 [0xbd4550e8477cabad66611b623618c6ae317731bb6cabf7ed77226b5be559959dedcaded6f95c7f6b5dfdf06e84bec60dd058bbdf7cd1d5dfbe770120305463c6dcdf9da14e8657ce8c4c14e9110ebe7977c176c4ed9d1891c522eb7a8845558cb3ca8a5d5376baa52e9c6e2949e32f9fae49f3de27754b4f9f113baa592b6f76,0x1994932e7bfca2c9d38bce2f1388c0919dff181230ade0981230a2e8c3e09842efabf9d09843880981be0b7c2ef809678c16f871779d058848bac0a796769fe3029e2c5d1f8b28e5cf013c9491cb9eff08b0d49bbbfe35d2f7e3e4eb4c15b011747296bf3e3dc11208fc35b57dcc23f2a26b7773a897799aded2f7373]) (by decide+kernel)
def stopd8_14:=stops 48 [0x103132814267e13d4fe09231eb26201ca326206062d8131a0a249e54fa1314fe08931e88340a098f9dc42324408992127e38844e491e96250a3688fb44c9095f048f8e47dd248211922057d32425fc127e915f1c40e324be9624192205fc10fcd1f8842c3a161419efb]
set_option maxHeartbeats 0 in
theorem stopl8_14:stopL8 stopd8_14:=stopg8 (stoph 316 2042 [0x48eb1a6055cb185d880611c80b132028202416e026c2020b239bdcdb00a019d6305166beb1828b08061d185d2014d404d038a00f42cab37330e20201c740f415c3880804004c080608050804254f596e018c200c200820041ff8f04c09183fe8e8c3e058820001ff857f3a0b10402606f814f07ff0d1ff88c04b3c6053c2747e,0x643052e10303ad185d0c5c2054b0136043171d0134b3a1a9040a0eb0409b015708130c2813602ae58047009b0d1b8217016012c026c305c010240b71030102e102c102a10284a40984091cf7f901c391fdec02806738d6fb102210204a04d840781bf04070e2034026c20303041e10163ad18480a1d543331d0134b3a1af840,0x27ae2dc99046464110030010a040904109914f90107806031ca3fca40d8ad99caeec0269eeaecc04d11fdd5c3d40050081a15d43b0098599ab657204420404f901e780600097080e123f122920808f3a742559881d235481f39ba63fab74640d840e8e903c3a40d0a9a3d5903a10380b54ce8d59036103400a019ce2034026c2,0x23470130058020902024972010b8822000d81026]) (by decide+kernel)
def stopd8_15:=stops 48 [0x9ed478ca26484bfbfd865fdfec02fe08bf0769e40fd602029a0ed4164108690e2305fc32f6093f1c9b03828f170f150fe00382bee027b509eb4076870509032fe02037b0769ac53fbc1031bbd2a08e08340a03aa5401ee8453006ba030e8223fc020abfeaa0bba3f43f8860345813f302a0c8fbf]
set_option maxHeartbeats 0 in
theorem stopl8_15:stopL8 stopd8_15:=stopg8 (stoph 275 2053 [0x168afdf7424d0824004c19903a016a0bb7adc720b077b1056460239aa3bbab816a10382a4150af6dbd68b208c1660bd0b008e19decbc9a6ccd990522a1f7041111dbafbe5e6da357be1cf0410867464141a904e3850540209828cfe40591126934920940accca288170a2404f0060302a20584c04d0164080a09c938d1c04d13,0x41c041b86f83f106c2641b1ab7f520d4f4a03496f0156783b55f43fbc41a0afbd77af83f106819d20cc20c8e6142841402c64068e90622448a414d11cd6e6b10c61dd04138ac6eee278774103e2a4061cedf10603bbb303be5bd63f73077c209833a33738d9cbede8c81e31c0b505d95c9a4db71c2368d5c24d082f087e41704,0x14ff106853fd1f8847226a20f82118f107c0348108a108810861084796ba20f8210409080107e4a41f041e841e1e579076107410722a9eae96adbb5eec09a86c0c93c287e09b667d5c1ea]) (by decide+kernel)
def stopd8_16:=stops 48 [0x1000dfdd3ff4537fb4019f4431333f0cc7dd8057e08733d7dfcc5005de84cbf8647fb00353479187908fe210d2be717f64afa65fc323fd805fc127e38bf880a6b5f78f94078ea042265fc323fd80125a27bc3c6c343f54108697f388c16f648801daff]
set_option maxHeartbeats 0 in
theorem stopl8_16:stopL8 stopd8_16:=stopg8 (stoph 223 2111 [0x8857085615215408654109e59db10a85a9c85125dacce423842b02908810aa024010a879a2a214c3485215f5a4288ad8d21400bc484f084e084e2df6b7741352c2f95f7aeddb2beb7521343e6bc2fa9098067e57adb5bc1ac0eb78847152110086b03c5d6212c8c0c9084a233763880a033b3cb764ced1944849058c84803257,0x3b218c0c8600df2be5e4310ef537816410b210a01b213058ebe0fb8deec86105218002c8a768f8302c8217cd4deefa816410b66b761fbe6fabbeae0fc290bc5bbc633f909e2a9c642e92e42e1adb1ad5c42d89ebaa0408427151afed356e6fc1a0194b5c7df0680652c2f95f7aed5f7ba90b4785f521640fd6dbd60ca8310b05]) (by decide+kernel)
def stopd8_17:=stops 48 [0x1275fc102be83dd7f7f7790112123f8ab602eef270084cc06ba030d012240c6c04c7c68b169aa02241c030f011e4a1fc430116dec192c114af90c99bd822d7f064a7d10dece373058b0a3015ac20dedff229bdda6f210b6028dbd886fe71bbb26206266425f6003373058a144056a1080ff]
set_option maxHeartbeats 0 in
theorem stopl8_17:stopL8 stopd8_17:=stopg8 (stoph 298 2148 [0xd721924a4409808d7628bcec5108c011bc0b239c8dff10c0b20b24f251a57a75f80b208d96b0f907945d40b208a75cfe5d43e1f537fb59f8ba9bc5c31753787d6676a906edbbc6a241b59cd7786e9a49aad2ecdeb59cc090056faad21b39789daa56861a45a26529b4bced94a49c1d3db80d2594a69dc1dbba4ec09808d57fbd,0x6752fd2e776d5b70fa05a91d89ddb95ad8088339c4ba9fdf07cb53b87673a90e04529165f677aaf83b83f7da793e70a43fb6d6f0a5cdea6feeae4fb51d3b9d4be487d5f7aecea55f41a4230fbf4b8b3110d22698abd12e6f12eab485dfae7a8f45625e0a756a4d7a9312a5e20cc912048001a477a8d749e7e72492f106590da0,0x19fde86ce02816aa9f63869b33e4304802b5ae988120257076809f7db28]) (by decide+kernel)
def stopd8_18:=stops 48 [0x23aa164d079e851f423babefb6195f7db00af82cc8fb44755fcd2be593423bafec9102beff6197f7fb00bf824fd2664bec9102fefe60177041a54fcb1a0697f0cbd824fd20bbd1222121e02f5808f2907820631e08a500f8e082187c04082daa0106bfbef9880ff]
set_option maxHeartbeats 0 in
theorem stopl8_18:stopL8 stopd8_18:=stopg8 (stoph 476 2104 [0xd225447548941d291242b22444ddef85f7c10bb4311265bdf05da11243acaece6f052c3b63052c11221bfaafbd0324f1108388581d0534706191061120738ec119842b8af32128b7c4478eddaa1b64470442844084360103809a81c575b57c103842f06127c5383f304d4b76ea9f1560e1039cdd76ce0d9c88d2c5e85443b6a7,0x12c11501b229c0cd8470f4cd914c114a066c114811461144395fa4509622700f302268674ea876228057a7226c0eac22642780985889f15c3227822741004057c2260d7682be1138113608021a0af844b82ebb489a08990898089708961309823e08962c286108f837b5758c44a829b0f70098d87b83b77bdb071c11282a6f3b,0xd01f8e611645904560122980134542d908b700651d63116c588ab3d0bbc2294b0098180cb08a40dc504343116a11685bf48b3010d08aa0cadbf1b22c8f410d08aa0d6c8b10d80ca5bd301341160115e7824570456803d8455060268228cd603d86361301345be22b022ac01ec22a83013411527ac03d8602682288d669b0b959,0x7f48d008cf08c50c45d829b8196119c58c6fe919a119811961194118a013411741b591921190118e118c118a7a04d046216230c0fa04d045c86d646104608460045f845f045e845e045d845d045c8adc066166736a1f80cc08a80571b0a880ddd80cc0c6ed8b30460114e58d8a108c0019422e0f5d6b2a085003296f79d810a3,0x160330311ae7b6c8c300cc08c10ce3762324230036128003f046b0ef7d234023200ac022fcb5bb30134f42158046a803f0eb188d42c4639e85f6117c5804c010a39d88cf08c6020851e80fc11a6188c32c085045e8041803f01f4db8245e06e065846904688462863]) (by decide+kernel)
def stopd8_19:=stops 48 [0x3fac036f04499684bd3f8824dbc2629fd336f044871f1e8fe501d28f36214843f826f6307a24d81991f7b1e887f058b0a6c60b348c9880fd80d818fb9b42cd008fe698c98819fbeec32bf7dd8200cfc27a9fc329fd64806c3e0fec6f798a3cbd0d23cb51e568c91027ef7618bf7bb0e68047f98b1adf]
set_option maxHeartbeats 0 in
theorem stopl8_19:stopL8 stopd8_19:=stopg8 (stoph 351 2264 [0x71253553280b0264e8e4f1039c20130564249ea26597af8098012a314c9481003c49a20400c536135f2cca71d603800218bd3193453cf4c80700b24f2cbeb01c0010c5898699c9e7eba7901c0d6127c1118944b2ecfbfbb7bfb38d88e368fd748a47df32944cffe79b5965537bd8d97d347a66d6608ec2c9b1b14211d862f5d6,0x910d30349964a6ca5d66df0d3048b337e2355f221c3410d24a326426c255dd017834a2a6d234e206e95136b67710d70309963a6ba5d66df0d702661fd69aaeadc43867e184ca56c64d64abba6ebfd342e22e260148342e20c255b56263a7c31d7da5e980dd2ce9a06e97136bf48ccc0dd2e3acd03bc909b495405809eca5e207,0x97518eb54a3ae554b5ccb7046df65462e8ca3a808a1c55746404084ad7f3a840a3adf0d2cc8dbc599a5f0d2ccac19d1e80f62b8674546dab833a0da65869b594baaf6921e7dd7dbd58862a4c75b2bb3862a0800584fa02612f869889670d2609c8a8b44c6fecbe2a59fbd689827225f6304e45c4dfd67]) (by decide+kernel)
def stopd8_20:=stops 48 [0x6fb2d10c0a3b01cac34cb8c081b3030e339301a2c09fb1931030316c098b1332133d7dc8667a62257afb924019e84bd0209330204c48999f8653eec10063f38c4cdf4331ff200f37d75d0f33d799a7d04798f4430d35d4cdf4329ff290027e920c38feb]
set_option maxHeartbeats 0 in
theorem stopl8_20:stopL8 stopd8_20:=stopg8 (stoph 235 2306 [0x4c6ac90a4b31120400404e87927d35f23a93c920274027405b42cbf480e06739ce720b69b1e89658a4070339ccb9ce739ce732cb2bfc844ba5d2dc404b8e8cba5ff2e508a4754e5a66132f5d332955d1934f3f29924e45e794bafacb94e5e8c435ad9944e5fc644f355d8dce3ac8d38e4a2ad8d72b2cd9ce300b41be9b9364d2,0x4b56912a92e52adc404b9b53f18f28f29c4c7956812992d52404b99cbf480b0124b46024b3b13e95c92c868c4b3a958984968cc4a12480970b2a12ac94255b3480b0113a84c459a491ebf9974c9af914532695a2a6928a64b9b26a2485cc452257eaf22d5a3e9da94bb1]) (by decide+kernel)
def stopd8_21:=stops 48 [0x49f3c08058b0a1263c2511817740b6d80ad6106f6ff914deed2f92410b6f612f40cea042ff2410363c24fbe02fec9881818b604c58999097dbfcc0066f60b146c509003e38489e1288c0bb8040b6d015a8e88006fee9ffa29bfda00cfa0b5604bcde8225f8fad]
set_option maxHeartbeats 0 in
theorem stopl8_21:stopL8 stopd8_21:=stopg8 (stoph 560 2356 [0x69ee8e9ee3130a0aaff7c712e8dbecc98415f1f260c26083a9363021c2604260016e94e8a25fc155f464bf1a810e4bb12fa3808703ac97c097b097a03b792f212f012ee12ec12ea4bc974097323d63e04384b904b886b38feb3792e077f525bcf010e264eb76a692dc6ae8f92da2b25b06a9712da12ce4b9552524d49430a5ab,0xed3daac7c98b0a24d25d0266416de4cc11f265c26582a901e048954962997932a5899425264c713245a4c8862640d63ee25bc54b263ee25ccb7931e131c131a13184bc98b052608d4ba52a4d91a896f09f1f01e001200b7e3f69898a35b498823e4c504c484c406124b991f261c35a03c11f32901e0349747e9e6261877c7cda,0x826bc3133c5be975f1897f0326b86fba4d68f1365b63e4d604d59a9b5ee9354131e7a23e92f21352135013104c497823e2934e134c5b518f86d3134a13305c4d2690178f934613447b6989a10997098e3d91268025dcd7931a47c983362625d8267cb499e0996098c3dd1312fc12ea133a5a4ce0eaa4924cd9675b9334134d82,0x4d87c9bb23faa24cfe526e8d408735935c2b6349812db07c626e4b7526e0f13000424db8626d0d63f68a1549b623f2d8999025126d48c9a909a7098a1dce24be003104da003104d982dbc9ad09aa252694764d086b49b209b125f4f2930c130a13085a180c4234989b0245abc6897b0970096e0331350134c1312069125e8018,0xf004d89280f06a404391f08fcc4ef84ef04693ba13b8134613b647c9da09d92534bfac9d809d70c4eb04ea84ea1e8f9306113a61a4e484e904e884e81ac9cf0e7a273827342730272c27288f939212fc12ec12ea010e1390138e294938c138a138813861384138213806b94d9bc9bf09be3da810e214cfc9bd3593784be021c9,0x3104fc12933c5be273027dc6fba4fb04693ea13e813e647e3e4f60127c81f93e213b2189f0005e1d27bc8f93da12f49a4e584f704f684ef04ea84ea04cb04c684c60403c0952b52d124df11fb793d813d613d413d24bac9e809dc09e705c9e60c4f19693ca13c847fc4df04f184f1044e512c7c08709ca09e11d14c2e03c044,0x4f104d8849f84e68]) (by decide+kernel)
def stopd8_22:=stops 48 [0x600c5a090b3d0210d25c4389c82628f390f370081a60098a025e819d41234cc05fc316c098a66f60d74061a02457f0c69fa4b52301ff082629ec904353e84bd033a81049981070286b34022dbd8325448452de702fe1312120c98fbd8e0401167f92064a7dc1e97779a83b48fe12f40cea042fb2410366000f3]
set_option maxHeartbeats 0 in
theorem stopl8_22:stopL8 stopd8_22:=stopg8 (stoph 255 2491 [0x7a6e50405038813a9e480c478a040a053ddd25030a9bfa2bbc50307527d2e2814f09f5c50208132c0623c50004fb86aa4e91ac9ec3c298a030a020a013c4e8802f05000e93fe13fc189fb09fd09d923e4f804f701275cf6927f0e64e804f184f01f124e7803104fd84fd04fb04f784ef84eb15117b880c414f44fc84e704df99,0xd5974f99db27d73bda98fc76ee4c7d5b5a0220eeee3fbd250b8e8c0e5004419cc27826cae50b16e5f62854f194f1495f4ef4a1415349f65d80451c62840284c284802ac0ed283ce4954ce28442840d40ab0da7c5079e71c4cb2830373141c141a5a04505060ef549416738f282894c0310793e282037f14121d49f49bf649412,0x6a51250e1e28742870d6501e05698f87ad2e286c15dfad684df799fc50d0a8b2ebe975f3b94325bc2834878aa7da964f8a16036314300b6f8d0ec4cb6b4250a002391da3]) (by decide+kernel)
def stopd8_23:=stops 48 [0x1e827f7ee1793f90247b6c2025ed7de0818c75497f88089a9e082590f9f425e692f921cbafaf3f1fc35e8ff60f15fdfec6827f9248aa7b11817f6853b813f79e879d8097505b6bf82bf027d097aff80e2770419fe4813e97f9604ee1d347fbdc7f92147a7d097abf81048e323e245c01ee449e23009012387c062c206ff]
set_option maxHeartbeats 0 in
theorem stopl8_23:stopL8 stopd8_23:=stopg8 (stoph 257 2590 [0xacfa58a7d265c7af4f648465c7cbb0a19a16fb5ee99fec7c95222f85dd33f0895341a7e5af4f8495b50d99ca1a74309974eda58feae8c0643626650668044a266d1b3e3328c4af28f99752faa6d2e5fd92eed633699d3d9c9167b774abb3f8499d4e8fdd7bb29c72510e3336ace267316a54fd12ce65d461abf54999431201e0,0xcaad2d924055beb4a5e9612e811b2c562557090a454a84ba595332a301682c88b976c1bb6c9fc9d63e65519c56a893549935ce32b5beeeeedcc7cc7ae76b43a918f5ced6540a72ce96da44aacd3e932c0a72ce0110576e767472e3e5abe3368bc66d15a46653a3e4e578cda2d880f019b4e8f99d5994feaececaed727aa550ca,0x324b2449665]) (by decide+kernel)
def stopd8_24:=stops 48 [0x10e67af83668fc421a5fce272070aeef470d0d551922044c9097f7fb0cbfbfd80423ca3d157f045f83841029f46aa864c400e1611e4bf821ccf5f03851fa4950c98801fedfcd068ff62d12fe08733d7c0ff47e210d2ff0884b2197b1ff87a18fe084b28fc7fe5fc10e67af84b28fd2465fc10e67af8762bf]
set_option maxHeartbeats 0 in
theorem stopl8_24:stopL8 stopd8_24:=stopg8 (stoph 252 2621 [0xea8d1b07b1443611e20268e87710728ea1ba8f10130388902444db7c0810b26cabe59cb9236f94d8a10140b2adf58b3018c95d809a2b6767518a455c06303013058c7c44df5edf258bfe23adbe5658bfe23ac80810b35fcb8b32fb06c1d78c75e562f05ec04404c2c6f1380e51be110bd818d8dafefc08109c4e08cbec40408e,0x57c80581ce2b78140583761b2c41000301406708946de02800754d7d6028068d3c441d52e2ea70d3d883612ceaa1b09710134b3bb2b4ee67c86ea10aeeb4e1ba9312780980765767f7aee9c83c9b9ce23058451f6a6a770622516f2e718eb17cfada73383389b0e9fc1fa59953700a0599cbd945d5be6c620]) (by decide+kernel)
def stopd8_25:=stops 48 [0x2044c9093f7bb0c9e91127ef760089f160861a614ad868563262062664267efbb0ccfdf76015fbe4838f8f4e27244c9097f7fb0c9e9112feff60018ebf8a9c7e1cb1fc406cd5f7a58fe695f7a4a1665132425fdfec32feff6017f041b347e5991cff]
set_option maxHeartbeats 0 in
theorem stopl8_25:stopL8 stopd8_25:=stopg8 (stoph 318 2665 [0xd5b6d60104365ea87e8cdc08a0952d6f18883b05c48248dc8558b4408a2d19b2f5650fc46fafdf46c4114de5e560f282321a6e5138902323465c8ec4de2d791552d608c8714736a219adf1075caacb2ec82f801404a06481ddd8b39d7c1b8d6040067f1ac20401f1a07286e471f1c4b59782312b73e705c9b89c20404a81ca1b,0x131a8bff9f9d659cca59ce73901d4cab1e9b8a596b5604082e7d5702302a4adc040808e1180b05bcdbc5cac9da81d0380e80e202c12f80996368809a468e471afeb0120260ae9f1ee8d5eae020048c79ba46bfa9be652880e03ff5e652caa03811fadd6543ec9a5d876b008212a41f60649624977f634890a18e3d5d3dd9bc18,0xb32e59248ed12c901d48f57954a5cea5d1ab22692963f5c807009249a488a49248070007000800b39972040]) (by decide+kernel)
def stopd8_26:=stops 48 [0x68b027ec64c40c4cc84cfdf76195fbeec10063f38ce4c4cc84df5ff2199e9889bebfe401e6fbd11e8861a6ba28d604f5899909bebfe432fd7fca400c7a8afa13d4fe09231e8663fac0030471f37a7c50423d3d1e9a8692e21c4e4852b434293e64bf]
set_option maxHeartbeats 0 in
theorem stopl8_26:stopL8 stopd8_26:=stopg8 (stoph 217 2716 [0xad825b8d635bd34ad70dcad60ad20ad20ad53595a81a5690569856905688e36db8ad013ee757cad01baa6ee9bca56acac4232b3c2b3804702ae48cacd0acc0ab5152ac42aa03fab74608e05658565056485640112ae82b1018958e158c158a157c15761588244ac3011c0ac20ac10ac00aa715957e154c2b22af8272a942ae42,0xce501866b2bc02bbc2bb82bb42bb097567680c335c7601042bac54aea0d2ba4b15c61b4f2ba0155dbd8ec020868b565739602282b982b94d656f856f056d86e572004505718295be15bc01145a334ada0dcae2359bcbecd372b7c2b7894ae10ad90c5701ac05e3d95be15bc0b2f54add0ad811f595b81a02c0acadb0ada0ad90,0x57a02b827c04e5131354715e0044c414cb195da009a46579857780f310920260ada1a161028e8dc10289b374577006f06e577006f06e579057885770]) (by decide+kernel)
def stopd8_27:=stops 48 [0x1687379d081c72f621869bfb26206266425f6ff30019bd82c51d1400c056a3a20bfc00a636b4397e80d08d071c023f82d58218147603958699718719c980d1604fd8c98818999099ebee4333d3112bd7dc8200c740e767a0b56083021c68fbf]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_27:stopL8 stopd8_27:=stopg8 (stoph 706 2797 [0x78d658e858e058d858d058c858c058b858b058a858a0589858905888588058785870586804305861bf2c2c2c28af818615fa013a3db4e2c242c202c1cd65830582858205818075058105808580057f857f057e8ac205099a715f815f615f415f215f015ee01d415ec57e5b808105540058352bd472b7be820500582306c4364e,0xa9672162a57d5840a0b757cb380b370b360b3502b80b342be5998038058a0589806f058000b68f5d1baa599059885980597815c0597058a05898596804085960595803815f03782bfc37afefe5af8102165400e016520102010057cb280b270b260b250b240b230b2200860b210b2000800b140b1300c30afe009d1eca2c7c2c,0x5657c8abb3e5a705a685a605a584f5f2cbc2c60df844c160815f000b02a4b514740269bf2d282d24af967c1690168e23961e13810213809a168c168a16881686239684168216804b80b0162e03cc160615ee0a02c0a92f4525009857cb3f11c5d7cb2e0b1637eacb3e0b3d00812be59e12e58601028adf1a74659d8040859d0,0x152c2d542d4401602cfc2ce82cd82cc42c982c6c06c42c149452d8c2d882d6c2d844702042d80af961e13b8d96be2b2d78af96ba16b800b0085a169816820b2d6c0204af961816b416b200b01696168016b057cb570b560b5511d52c6802042d502d4c2d48afab2be8cfbabe5a888eacb300b1937f5f2d242d4002042d3c2c4,0x6f96121a03a05ba08e18fda6d610e0dfb161010496e616e4042a10b711bfacb070d01602ce02ca02c745657e02ab9f0204565b808e5b11296de57cb4900580b5b232db82db4472db02cf8afc65b585b5059b85990593858e0ac205005815bdf51969c16884a02c05b485b40acb670b660b650b642be5b1004085a685a195f2c4,0x5705b8a499712424b05b39d67375e5c212b7cb0d0d2df82de801e8a6908fed2dd42dc4f1618380c02a269ee6fd3cb0b1d55203a1e8dbe5c1858506c60359592df57c7e2e082e042e002dfc05f4365bf119bb7cb7d0d16ba417d031f0f5b7ecacbe296f9b6f2df02dec9796f46bb090b7c0740d96f216f016ee16ec53cb750537,0x5be5c512ebfd2c54d65c091f3126abaff16f01a5c485c20df2e0c2c5003fc2e89b498b8000520b7b1bfaf03fc989c0997ef49034a96ee00a416e437cdaf2e2054b860b850b133e26372dfcd7970e4bad981fe4d4f04ca47d1b97a372dd8f6bd7970c161e046ccc13f28a70a424b1d0cd04fc55d6b00bc170a02dc161c138c5d6,0x6e46b2c78f898b9235e5c485c88df0110b16386b8c07a2426d8c25c4162c6c14c6edf2bb14debd5017801400dbea9630058211acdbe16092938131e02f12baecd0b04d79720171e171c6b6f8530171a1b5e02f0a962e0530107355cb820b7c029825265c09d45d7eb1f870cb790b730d2c5835be5c612ebcb8b35fa06112d21b,0x1734173216f66b8e9e096f97301b2e5c6f8a6e5bb85bb058f875203a05cb05ca88a50beb2e500a842e4c6f9]) (by decide+kernel)
def stopd8_28:=stops 48 [0x7fbdcbf97053e9c67264c0eaa03a501ee8f107148390e3e1dcc098d301ae80c34048afe3575f420a884699a97f19297d10c34c04db0116dec192c1148e6f248144f997b10c34dfd9283266f609b4045afe2291cbea7cc065e391ea603830a87710fe2186980b1614602b58417d801438ff9]
set_option maxHeartbeats 0 in
theorem stopl8_28:stopL8 stopd8_28:=stopg8 (stoph 525 2655 [0x71adbe0b705d305d0862e94d7974837c05e0b850b840b22016e0af1358a1cd572e782e6405b82ab494a900063022eb0fce5cb85c98696421b6f2e8c2e2cd6df04202ab008ff5b7cba20ba1252e806f970616406b2e7401ac2aac34bfac87af10f46973e02fa1b2e786f973a1b970016fe173817360a55500be8536804385e36b,0x6e597057185d59ec7956615086bc08a0b870b2c19cbeced39a5959e8b1e55914fd7fb6b6bcb2a2df6369ede2ca4b7dadaf2ea82ea42ea02e846f974a17401712164e6be65cf803d0558802f05cc0697481710164c1adf2e1146c3175e02f1ae52e186f9646027e15e41acdbe09f855705488031802f12ba19a0b705d385c785c,0xed82ee02e182edc2cd03714ae619970e4bcdc52a1c0508779fd97976c166615ca7b1e55a05431aff552ed4365da05d982eb2984d79b97646bcdc1af0bb10d8baf5e0d785d805d7830586e5d71af372eac2eb42e242cc8b6297586a02216012018508cb880b3105b1bb7ca19b14b860050005e032cbc6602f12f75dfa5d585c30,0x302d42ae4a7bb77a7977819bee8ede9718167a585ab816a157053e5f6733ab80887b2fb1716167815d0380c20ab70a882dbbdb7a5c5059d96172fb53b30110b5a52ce834048150c7656d2ebcb390d338bbb23cab60d54d83d177438db166e1bf32ee42ed82ee02e242ed4023c2ad402282ec42cd82edc2e20b794c61b2e18372,0x6a7671c762e3c2e382d1c66e165ee86e67e971a168a00ce0b57f458f2af4a7b3abc7eebec12791ebc05e0b42024f0af32d43d2bea5e10297823824f0abc0a9235017894a671a2e9149780177e0a1bb5f62d048d5c1830abb19dd0cc5df1654bbd0b40350130018c945b46194cc6bc2ad0b3f2c6c0b50aba2d0c762eac6f967c3,0x1be5e205ab85750ff2b042a242f0cf37cbbd2d296ac1aff2b000baaf737fcad93e5a60cc1830abe1d771dacdf2d2c0134018c95d94d03aac762e402d2097ab]) (by decide+kernel)
def stopd8_29:=stops 48 [0x2c5851829810b060b05a6464c40dec31f3000c1147c685a6011fc329f760800304f9f992c7f0c8ff6017f0440147ec9102fe087169fbd640d2fe197b043b74fdeae1eaa0e86284032d8f04526fee8226a1191be8c5507f2bf9ad57d17bade1af47fb0788e425a8020d7f7df04fafe1d31cfb]
set_option maxHeartbeats 0 in
theorem stopl8_29:stopL8 stopd8_29:=stopg8 (stoph 267 2698 [0x2af1577776c6df0abcb6a5b51cc0930acc2d1855e5adbad1f3578e022162d84b5bed180fc465b016f95bee3602805af816d05af1af8f2b1c0228d796ba178c3fcac6005e0bc53c02f05ae16737dfe562802f16b9bfef6a05005ad8045856202874f337f5758b5a1fe5618032030a962d64b7cae80c806c5ac057591e56105af,0xf9aa36305b4d4bd2132f440274d65dc5e812eba65e785e7004e85e685e69e2f302f2c57d6cb6355d8bca2c9dacad394bc92defbd2d8baa0b92356f96dc036e19c5e40029856786cc681b703772975216da73014c2b388c1b70b6c39d9be02401b175a37c3293501f82f1c337c3290b6b00830af52dce36fb83290acd0a940048,0xaf8bd80d2f5c2f3074bcb0dd4bd235ca2f8bd5008727e6856b9f99b4697ac17981a5e980a485e89298bd53c5ea869beb4bd42d34de2f4c2f4037bf1eb1f34bcdb46a8292179e19d197a61998292179c47]) (by decide+kernel)
def stopd8_30:=stops 48 [0xb66835bb015ac20dedff229bdda5f290216dec2d69fc4246be1574fe69af8a35813d6266423f6ff3480031f7b712105cd0b660106b74056a105fdb3ff452ff496801f3e85ad1f8848c7c2ae8fd21a63e13d22667e194fbb04018fd335f0cc7ed803cc13e924069a5f780c1449e8fe19f69f57f]
set_option maxHeartbeats 0 in
theorem stopl8_30:stopL8 stopd8_30:=stopg8 (stoph 251 3018 [0xac0d35a17fed2799ff37dbfe12fc0f38597de17dc17da38d031c717d849545f59b8d17d417d23fe2f8d2fa027bfe03485f38e0dff2f982f9427fb5031c2f901f9a6f5031c2f7036176a3fd7ce0cbd53016057197c617c44baa72dc99f545f0898b2f804cbdf35cbde0bdd13717b80baeb2f6cd6e2f6c5708865ed05ec85ea162,0xffeb3fd5ff365fe05f61697de1be3180017f617ee17da17d60452fe8b7d2ebe2fa80cbf90bf60be9026fad365ff9e2ff80da5fe8697f818bfb0bf23c69f145f30e97f417f217ea17e278be80be50bf82d2fdc2fd87fcd2fd4d40ac0bde253e685b1a89fa81583fe5f78697e85a62fccd5c17ffc17fdff2fc82fc4d4bdd0d93c0,0x1ff9feaff84c0d3c5ff060601302c302830243de8d031cd66040fcd180e6e1460306028ff8be34be80be60be500c70c0400690c030f7a30083004362ea06385ef9ae7e03486fc]) (by decide+kernel)
def stopd8_31:=stops 48 [0xa7d0b5a7f1091af855cbfa44c68fafb448344fb936480914c7c23d805ad3f8848d7c2ae3fe11a5be93523d7c7f0c39be9011a9f42d69ec4246b61574f690d35b189a3d75090116dec2d69fc4246be1574fe90d35f09e912064c7dec6260901168f5b1fd20cbd5f3bd8fe9030a97c2d69ec4246b61574f690d2db7890005ccffb,0x48696f84f7c2f6f611fc5aa6fa412d]
set_option maxHeartbeats 0 in
theorem stopl8_31:stopL8 stopd8_31:=stopg8 (stoph 167 3086 [0x411e4890db17ef8211f0c522952a5d788c2c6271234d6312b9d5c6dbdeb5bc852045091366fe11409429f0c5127211f28748524efe9c4f9226bf91c4db2b044e27c75231f7bec847c7129fd17a2fde2e9b880bc447c6c8463112c9298964dbea88c4ba6e397fcd14ca4e24ea57253aac2289e0560ff9c4822f69bf05fff05ff,0x101053f5f47e845947df3b089a6b04a60a409b0464a9094c86977be084a61a04106cbbfa]) (by decide+kernel)
def stopd8_32:=stops 48 [0xedee20f6f20ab9add1fc772c0ab9a5ae9062a97c2af79777b68fe48f57dfec2f6bf90f4fb482bf4fa16b38b7bdac7f4808357ded23f827d5f0e993fda4dc9fc2d6b7855d82eef671fcc2be1273fd202053e85ad3f8848d7c77281571fe28d34d7d296490d1a8bc8713923009ea3d943d8c02d684db4fe21235f1dca055c27aff,0x3fd9214ff48f735]
set_option maxHeartbeats 0 in
theorem stopl8_32:stopL8 stopd8_32:=stopg8 (stoph 117 2056 [0xcf1868185e015879c1972dbe30b00d789f97d407ef7def8d0b680400f1acef80640c2b0c333c6190af30c4f38261816365da59b6d7c61806f4c2a2c2fbe0fa6149630b8f7a2cc2d009b0c2f1ff30b0f01367826171e985a18582ba815879c1f6be166158a8b2ebe975f3bea6151e34c290c283c6139ef6a4509e2284165e0d78,0x2fc]) (by decide+kernel)
def stopd8_33:=stops 48 [0x93a09f51f9c46040d34aaa27e43427b44c9397f0cbdfa5ddfcdfedfdc02fe081a68fc4f65fc01e6e7d01a68fdefabfa54d12a25ec01e6e7d03ba8fce2303fc5e2197b24387bd8fe085e28fc90e793ff4178a3f4a79e4ffd046a9fbde41eee416b4fba1eea9fc2d6a104db69ee8630196ca4d7c22667ee884990fdf]
set_option maxHeartbeats 0 in
theorem stopl8_33:stopL8 stopd8_33:=stopg8 (stoph 243 3042 [0x3114311c666231e0958311074662286f1888382560c432c6218ed63cc422c6210e028037c6171ea7fbe142533c1b7b63188258c130c000c400c3f0c3e0c3d0c61e061d861d061c86090a86cafa61d1cec6810600fc187273306030e07422358461a96da30dac60e96cc11021b3061b861b16e76c0651530d40d982b7b0104161,0x63181100090063106308630062f9ac5cc5e02200c50012022262e862e1acc5b0c5a0c59033160155d62e62b862b062a86da62a0e98a63b155f5a6290e0cc510c501ca8524189e58d08803138889b5989e189c395f76563cc4c0dd57f98966b34c4d1fe62500901acc4c0c4b0c4a19988a3bb798923398903ac623012b007814f,0x72a04b8eb2a04b8e31a4316cb0663416f31a874c5a03718c8019201927b0324a7cae0e63486341e319c31943164314c0a4831447466319198ac7bd7662a863306328090009006320]) (by decide+kernel)
def stopd8_34:=stops 48 [0x2664264e5f6ff30019bd82b50827f00298dad1e5fa006228d11f4023ffe6037d8718c18999399f8653eec1003c7c3e151f06871392193512b28992127ef76193d2224fdeec011f02c38c4ccfc329f77d001e3e7ef7f0388997f0c4ff627d00ff]
set_option maxHeartbeats 0 in
theorem stopl8_34:stopL8 stopd8_34:=stopg8 (stoph 296 3179 [0xff3930901fc32923f96722acb224d2ace3b10816a0aac06c152972698dc12c8ab062c02546a6b7ba2010cc8ec4ae3916a28804300430095339025468bc407a00431a4add6b3acb39ce4043326aa03d00218cc56d34e2965ad50204b0aac7eec44f0816a5958f373557f9f4a34eb3407a35c7cbb5a3b11a6faca5f1a56f95b38d,0x6e4d289c5c4a3758ca42947aa4c4746747620dda3ed7696381043a50c745a9470cd1d836274618d8b532da624d8f32839c2b2ac4839c1b2121fb5bfe52e1fa375ac4abe0e655415d091cdb4dac9bba54dacd541c500811c4a826e385d5c0c191b8b3a8242009c1c489e05a8e8c2331ca83161be455407a20279faca31407a359,0x54c240b003bf32e8727877e2d4a39b412ecc3fd7e0947ad4ab2dbacda72d7ee7a75847e6b8b4d1763d6a626a34c7d]) (by decide+kernel)
def stopd8_35:=stops 48 [0x8ea7e615f093afe0af3cbebe2c055abf9014f2faf8907409160ed531e3e1e147f082abfa8f21834049abf84ecf2fa4b30fe718c1bd826dad9245808b3cc7c3a0e0cbd9c6306fe99938337b04dabe08b3c8383035c9e43c1804acf2176c3f9c6306029580ad61060d6dbd8a65a3cde4622847d2f6717f80f078ffb]
set_option maxHeartbeats 0 in
theorem stopl8_35:stopL8 stopd8_35:=stopg8 (stoph 375 3235 [0xca80ca735ca18e89128e6c248661febf0431b0cb20bea93ccb112218d84925fd61c31b12a51e5d70d32d2634bf6f32c03294375fb889d611f995e039c1a6eb168995c4a9920e70e13193313ed6ff995a1aaeb4e988ea3a7c656129a6f1198f3140ae865588eff99540b9b599525a6375b874518aa87dd1d9bbb066eb97d8a6eb,0x970197c197a37f429c63d024dddfd87a876319eb8f32f0377028cbb0223176d1a44dd7dd987299741a65c9a9bcb632dcd40823da39b86eece0d1a65c091163d0a620a33bf7decdca32ec4f020832dc38c7a24da327068cb63dda332d4f7632d032c408995e2a1f721265601ebb799666bf7253acde7375fb829d669c48a40540,0x58661ffbdb27e5da3e5d9df76b4bb461be804116330454532e0c85d32e0d6c4d36dbeae669c1be88128ee13ee1ea72933bcb60d9d508a06112eefef9502080fba3bbf7de95ad75d1e8126d83f37d456743edd876b4bb197e197c0c523afb6619bdbccc00de5012832f437532e0f66ecc332fc7404a1bea28db0ed0ec87b37489,0x3308976330032e832cc085fe134d808805085fe2b33e4df4fb674cb9025121c201eb00410127b83d61]) (by decide+kernel)
def stopd8_36:=stops 48 [0x10c152b01cac34c38c60cfc1a2c35fb0a72c09fb1931033c3133213272bb7d9800ccedd6260d140303fe80b14745140014ac056a3a20019fbc7de8014afdb3ef415a007c7eff617b5fc87abd9af4f2faf8f035d9e427e48e3e353f827d5f0e9a3fdee3c860f7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_36:stopL8 stopd8_36:=stopg8 (stoph 744 2793 [0x8f54c04f006d0bdc0bd01ddaa42806106680cc51303d494cd40cd335d3d66691299a24b4ccd0009225999e0124199c3a1466686660665866506649fd519904a66386631ab8cc513175d7fd5198a26ff5767fabb47abb5a5dbdd823f31a40edefa2438dfe6459628f3228c09348cc41fe64498126619e35cff322057d83e03242,0xa0019fe19fc19fa00da19f819f62667d0030003080278054067c8e33e033dc33d833d433d033cc33c833c433c033bc33b833b433b033ac33a833a433a0339c339833940184013c339001b4338c3388338401804c0f500a50ce0006d0cdf0cde0b090cdd0cdc0cdb0061358cd00124198a2666d066c866c066b866b19f94cd505,0x9699a521a50639a4e1a4c010a1a4a1a481a461a442669082f5cd200d1f0d1e39e68e899a3800e200d61a364b3468716163a7519a321a301a2e1a2c1a2a1a281a261a241a221a201a1e010a1a1c6b9a1a1a1a1a181a16638b342801c401ac2c2434247428d083596143a95fcd19c2198c2719a0e1a0c1a0a1a081a061a041a021,0x4b4cd470d460d45133510349847350c3508010c350427010c4cd401501f475b961c139544e69f869f069e899a781a2c239a761a741a7200861a701a6e1a6c1a6a1a68139a142a03d1acb0d1cbafe28ce30cd50cc71334cc34c834c403c427338834c04f5c06b0d2f0d2e31cd2d0d2c01080596183a5429a564a695003580510e,0xb121c8a4cd470d600d5f2534a43578c7d73574e79ab86a9809e1ab61ab41ab21ab01aae1aac1a9e1aaa1aa81aa61aa44a69a08f8fa96223935fcd009e19901a7e1aa24a68c86a81ae6a789809e23ebea027811a067209e39a9c009e1a9a239a986a0541296203954e4c0a80d4b0d4a00bf0b0f09caa2794d49004311cd48157,0x6c0665899aee1aec73cd750d741335cc35c835c435c0354c34d834c434308f2c50271aa07a3398335c33284f9fae6b786b706b68a9ad873cd6b0d610d520d4e0d4a0d400d350d2c133470342c8f2c4c71e85d79fabd19f419ca19ac19a019921ba66b5129ad21ad06bd7359c359835943590c7358c3588474d5c7473584d404f,0xa0b1809c2a81ea536443640363c3638010cd699b1a1b181b161b1423eb9b121b101aaa00861a641a1c271facb1709c2a81e8ce90cd90ccc134cd380ce80d870d860d850d840d830d820d81022835c0c20c9002280b161c5a360094d7f35cd7e0d7d15eb4cd7c0d7b35e535e835e435e0d7355034dc4cd0d23f5962a38d467386,0xa033f033b4369cd74c0aa0da60da500430da40da30d920d882535ac974f5f52794d1e0d1025d3d73688368433ec33b03680353c34e44cd0f23cb1a1c1a14ceb0cda25999a2729b3e1b3c1b3a6ba6089929b3873d30860366c096033a83668d794d990d980d970d9611f5960a71296323855af2d336543650010c364c36485407,0x1ade23ab8e6d686d606d58693068b06d50980861a86079a762b34cc34888cd121501e8d658e0df57f74323068006788669066791ea6b186ab92e67f8678002186d492a7aeff4735b8d7358835584ccfe0cef0da80d810d790d6d0d420d3a0d2d0d210b1b0cfd0cee0da711f5c0430da80d930d890d6c0d4b0d4125347c344401,0xdb70db6004339e6da86d386da06d986d906d008e6cd06d886d81ae6d786d70980861b041af41ae0]) (by decide+kernel)
def stopd8_37:=stops 48 [0x27066762a1404da022d023d31f2a832f435ca042263e4d030a812b27e0b5609c59f983496088d80df61660860a9580e561a61c63066263e458345607fd80b16146029580ad61060d6d831b676fb914cedf7369810b6760b5609c59f983496088d80df3020058fbf]
set_option maxHeartbeats 0 in
theorem stopl8_37:stopL8 stopd8_37:=stopg8 (stoph 557 3512 [0xcd6518c9c49dc921288cac7ab28c2a34689251f5c82a22a93d7ca7853b5203d060d1a144c52e934d3853b524e50d16352e49a060d1a15f1975c9da2b69301c0d65cc2a346a5d74f204e840219cf2d7ca7713a1208305ed1994021859e7a94b24ca9ebcb493933454d27924cc01c02e68c8a9492628a8a972ea8c9a010cd74f39,0x78d00d62d7404296ed649380b595b1449a8592812a529e404333f929e4729130248ce739ce40610804f3394ce7a3ee8fca03d4c80da66bea2c80c26b0248c8ec4804f2524c8537402901a013c01b47e2a05a244c217001844e635103d4c8d1e6bc9270672991fd482520b411013c18ebaf2994a29b81ea122427917bc17b8013,0x151474981ea4b8ad127a0ba124f013cd6981ea640433275d00f46255a1d127811d64a40218452514b45ac932ce532ce4ea491f3af9010c2c9c5124dfa3a68eaa01e82d657dd659449d84750e531133529901e2126755384900d6167274d0210307405d97a5126c0a52900d612b44b516b24cb39ce739ceb9113459ca67051e14,0x1e1d3475500f416b2cc289413627ea482a22eba3aed480861265cd3ffa27456ba7b5211669809a693a6b30adc918eb808611e4b34d549d35b925ae981546404332692bd345272d266c567424b39ca74c949cd47a51eb5915127c009e744f5496496656892c94945ae49809e0086164a0a4c09211c04f1308d0ae923b6804f325,0x8626114f52a201a04ca31e408f350a0896b9455265a70273a55d42886a2092e7c64a649a9480f410b44a52f13253b52815128610b5b1ca94c0703521a93202742010c47e7e729a44820c1034021859e7b44c14cb952991f344a1003800279f939527d57f480862659ce79e5d12ce4a25124b345249934480863c4c24d44d5481,0xb3af938a69056bebb48ed124f3293eba3d5add665c85e554e3028897ca315af1ee8f55a2510ca6ae423180]) (by decide+kernel)
def stopd8_38:=stops 48 [0x6ae99853b4082a043028ec072b0d32e4266a41c67284c4e34c0c3a09353f046a04ec9e82d5827167e60d2582236037d85982182a5603958698718c182a163e5d809b61245808b603258229677f980df616608603958698718c19f9afd813f6323020c98fbb]
set_option maxHeartbeats 0 in
theorem stopl8_38:stopL8 stopd8_38:=stopg8 (stoph 353 3372 [0x20749075187510750874b06b806b78fd51d401d3e1d081d144602186b706a707458054074a86b68fdd1d121d061d3c1a942674c06b6129d101d0400d01d3c04533a7454e9c0e9b0e970d6b0e9a0e9935949ce81350288978f3a4c35387f2933a603a5c7f6933a4835283a583a548f7fabe7a3a503a4c3a483a4454e900a5cdd3,0x761804a876107608760075f92e75c875606b58748075f075e875a86a70fbd1ad4479d641d781a941d761d741d723f146b4875c075b875b1ae75a875a075987590758875807578113ab83a40973ab43ab08f54eab0de5df9af9a8d6835c58f37d66b987460749804007438755075486b90040075406b8875387530752874f075,0x3b4802003ad405b43b6c0254e79db406461db26b812a1db01dae7c94040076b06b906b88047876a876a076987690768876807678762876707668766004a8047876586e7650fad7cb4764876407590763804a875e0758002186b806b7804a87630ff3af435b835387da8ebb0eaf0d6d0ec50d4a00680eba0ead0d6c0ec5022762,0xec0eeb154ceea006b3228e6bc1cf35e0d78f7cebe2a20881e5c3ba43ba0967738e3b9816772803409c67720a80d60b3b8c3b8801c45406c0ede054cedf09d59dbe079dc21dc0015c1d1e2a6bb8984663add580d01aec1dbe6ba6acede055b0e8e2be6ba89ab74aae59d1a1ae82676e0fa51da473cedd018b0edc3e3a3af835cc,0x2ae4cef00d7c159dfe1df20b2735ec7c6933bb801b03bfc3f9dfc1dec2b3bf435e8c73bd43bf03bec3be83bd03bc03be401b03bcc35e47caa53bb80f8cef80ef70ef60ef50ef40ef30ee50ee30ef20ef10ef00eef0eee0eed0e]) (by decide+kernel)
def stopd8_39:=stops 48 [0x257d08b68fcc06fb028ec072b2f30e33931832614bd126a81d54074a0cc51f94801bec07ba028ea400e563c45e61c67252060c7834c16aa0ab53f12da10151e82d58218147603958699718719c9331d0e4d330d2280d74740c34cc6c09160ed540831a98fbf]
set_option maxHeartbeats 0 in
theorem stopl8_39:stopL8 stopd8_39:=stopg8 (stoph 472 3840 [0x4cda634f2259ca3984e7c8ba67e954c0c1158bca72f8e48e44d260740ac9524dd181d063c64e445016a7b944a691900d82a4e4c95ca6a967228f901b0172ffd2c8d2605a8ef4e894c0592b2e98bce739ce413011f9a585a61ab5f9a75974c0c2270a04c0f1e894b09d2e9aa49eb8184472e992baf2e05109a63ee005282ca5d3,0xa048427809c100984b844a2312718b4d4acb5cb9e48ed2d6bb95cad356bab96d3d1449b4924a78e48fae99274d3d63aa03605122cda6301b0ca3a7ae4d269299639349a49f4a78ea9234d2d016a0bf3d12a02466203605521e592a9b4bf344f378f1a3abac68132e98780d86baa52e9c603602cda4068138c8580d86bea98bd7,0x551295caa039c97c701b08e5dcbad78f2d142554c80d82a48f2e6d3aee8cb1cb44332f9c748954cb9686675d8914984994e7202185f12ca396b808647968415e612a811de4b9964ece65c91f1c07f23472965db0a060c27ff144a985a923900d04603f92e03400261956301c44701a09701c424ff3accb9d51c08e089c0681a6,0x709939169c1139278e99449cb4d31d324c9c0680cca74681830b4c095633293a7a809a6380d023bc617a164f475538c3c807f09cb4b0071154c3e397203f8047064539b4982421009a24535404e09d1f38e4ee5d1694639396922699464ee5d169014b94dc9a72ab5cb471228ff1c79772e8b461a37173291d224e812073848e,0x4e9d2b7529d5a2d3c24f5ca2ead4af103b84c9f32ba9407]) (by decide+kernel)
def stopd8_40:=stops 48 [0x2d5821470d30d32869747870106c2dfa1aed01e351c056b1f3e9fbcf827d023933f0e9a3ddee1026068f811b01e10fde7cc2049d3f040a02bd1e886051d80e561a65c61c672068b04ca82394079a3e7512c28f9b47cca043028ec072b0d32e30e33904fd40858abf]
set_option maxHeartbeats 0 in
theorem stopl8_40:stopL8 stopd8_40:=stopg8 (stoph 386 2896 [0x7c392e6cf1af1ee8caf2559f0c1f0a1f082a7c187c108e6ce9ae02786ae899f021f001efe1efc1efa4a7be07bd87bd07bc88fcf3674d78f949faacb2bb9ad4f780f77259eec38f7515ca6ce1ae9ab975f9e99ee8239b34267f3dc0c73dcc4d33db83c742c74d394f6d354f1cf72154e5d53c73dc43dc03dbc3db83db49736642,0xe2b3e683a684c1d00c9403e80594f991581443933e603d7c3cb809683b003a643940368856e96acebf0e4f0da10f970f960da00f950f890fe7c698e7c307c287ca07c9802787c20991f181f10639f001f241f221f161f061ef8639f202a03887c7899f1c1f04639f121f1a1f001f181f16139b3e11f140b3e24567c40a9ef846,0x7bfe527f686fb1d2d33e983e743e6854f98007f09cfa60f610f310ec40e9d0e540da60c9603f306f906491581c04a761872986d28ae59f4a1f481f461f441f421f401d841d381ca41b48021c1f3e1f3c2b1be019205604581e7ce88e0470acf9c350f4cf9b0f600f2f008e159d821d361ca21b4602423adcc95008e158dee0c8,0x41f7200d047aa603f87dc098b3a083b944e31668f878507db9180d04baa6ff3e403dc83c943b90e7bfc9fea1bf019283ed83ed43ed03ecc3d883cd41640458981161f664a7f3ec801c43ec43ec03ebc3ea48cfb023c9fdae7eb9f5e1f5c4a7d688e68e9cf7f93fb47d607d587d5099f521f1e1e681dc473cfa8253e9c4701ace,0x18e7df87dd003407e1803f919cac1b502a696803406a5803f87f3f083f043d903ce44cf630f380fbf13c701fc3b143a783954369c022c149fea3f000f3efc47940910fbe0fbd0fbc353eec4dd19f7]) (by decide+kernel)
def stopd8_41:=stops 48 [0x108c87c7e4111904051d9fbcf84dd07ae9fbdd85053f2caa76f3e26947d6a3ead3f7d4a3dda7f50201cac7d3a3e9500e54b4b1f46807287fd8fc4e2c7ff301becfcb1a63e687449ba0d020d831541a4fdb07f282cea8d02c58fa147f7016ac7c5ee8fc45c63e1af47bb078a123d3f7bb0bda7e43d4ec57e408d7abd]
set_option maxHeartbeats 0 in
theorem stopl8_41:stopL8 stopd8_41:=stopg8 (stoph 275 3899 [0xf47022cd538fdbab73f4c3e7401fc3f483f44022c3f404fdca2ce89c043137ea89cfcf2dd397eed00fe26acfce0fcd03cfcc009523fdea2588e7eb9f960086239f9473dffefd12c21f92267c911527e4002188e7e39cf7ffc144b003800e4d35699f8c73dfeacfc51323f104f9eff9558dfc393e7c7ab3d942979eadcaf3d5cb,0xc04f253f88473f84e7bfe5f5e896407011d2d394fe035f9f1fec512c64bd9272d3274ae5ab4dffab97cfd7579eae5f3d59fbe1f7e1fbc1fba63a67ee07f572eb9fb62658d1f08015026ed547d59f3ff3e554fa40ef0fd609cfbf0fda0fd91503bc3f60273f5c3f87f3f9e7eb07ea88e9e3fb358fed51f7e264e8e04707ea16fc,0x538ff635aa160ba02abb78cf680f5209670ff10fec159fea1fe01fe86a7f987f918e7f5119fcfeb0fe90fe30fe00ff10ff00fef0f940f730fee0fed09a60279efff4e89660702064b0fec0fea0feb133d9c3d40289f528fea39e7b307a789fab47f48f054a7f408e7f39cf7ffad44b287f307f287f2099fc61f261e9c23c24f3,0x29ff02a7fb9c9272]) (by decide+kernel)
def stopd8_42:=stops 48 [0x66f6510815a148fe0b50cdb1f76817f4322a25e4813ee51f816a87dba3ed51f665fbcf82135a04460b547efb147b70c8a7efaf47bb4ffa7ef3e08740dea1a4d077a82f54fc31281b54f5e080cdb1d075d80a76020d831710c743180cb6035d816910c6d4981136031d40833a20fbf]
set_option maxHeartbeats 0 in
theorem stopl8_42:stopL8 stopd8_42:=stopg8 (stoph 466 4086 [0x807a00649158e913496898c9020cc293ea955a402c02b8402847024c2dac2bd425a4020c209c5479907041c9a01220100106200e200c200a20082b4a68018ab549358e057080108f26d012620002a405705f185b504b4119ffe012c462a0022a800095d33b47ff8e0160b702580f3ff83ff48c91600580ffc0ffb0ffa0ff90a3,0xd610500f34204c204a4b4090720460e0a0c9820442042011c3a4bb4a0402a487e3ab407c4058404c403040104b2979a65e999a916901e1593a8053100108b6d096a101d101c101b101a239740644060405c405854940488e46a2db002b840544050404c1680909aa9523d1c541eaa0220126467c500d82020201e201c201a201,0xd03615a042201007a534c9d63a0644680c880a080688038ca54874048881a881a081988190e92ed280c0803095532b58e8f281222062471521e03f8810081808178817080b91a00a244ca5f2632502d102c0d2502b15d4481163a4bb4e14909404706751f5495d2a94bc532d4cc54895235205420526a81409a04e00a616dc12,0x5647d1454c5d475481299f4a3a9f49852c2b2a07e2b40f872603f89aa34036081e88e9816a2aadc980b02474a9531d51fd2b7214812e2494c7d4814ae5833824d4c85483404082a06c2b40f040ec4772940e855374608c0ad03610221009127a646b1d03910382340d807c45681b86939f470f4f3ead28a5592a90a9c1e04b0a,0xa6ad1ca60aa31a25b456ad34d5a3b4c2546952d5ab3fab572f9e719504f104e104d15cb38cb951ea616a35ad762293955cb4130d7572a0966ac4526ae5a6ad04a10491048104710461045120a53a989a8e2847f10441043158e0e0c9a2b4090f410841043c907c4470f4d04008ea28681f115a434ab1551cd026e3adf61a07c4,0x35b97d0f3678de82c082b82dbba82b16f663482a96e5bd16f2a0a878d011001d0414c3665482906fb33ad7d8e0f881eae5a3a0a23014a96e03a5a0a016de23749]) (by decide+kernel)
def stopd8_43:=stops 48 [0x1097dbfcc0066f65082060e8d0c0bb9050013ca0b208434871182fe1852f60931f82ac3401660861a61c6306fe819e19097dbfcc0066f651014a840527f7409314cfdd02ad834314c6cd180a30028f8116908fe034e3f862f622d308fe81a74fe81908fdda0018ff3]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_43:stopL8 stopd8_43:=stopg8 (stoph 710 2939 [0x3c0f5520d020ce4607a11f337401b8334c375c7dc6f4198ef8a832906d20c84666e0037083191fd7df2799b63b8f418837d90613998cd2100a0d8cd10c9c2d699a020c00505f05f2b69905e3d2dba0a84666781b1aaeb76de82e082c92f4158414c6fea66706875a0ba0b6ba82e1e999820b617ad3199620b4790590c66505e,0x40083f8a809e14155ad341f89507d107c107b107a33e83c82c6a97c841758ed2602788390831883109eb02cc32aff81665aebfe83c083b883b1281663ff6540b30cd4359a6c2ef20ea20e83fe4f36839866f805988391ac26d0713bf199bc7beb8f80dc009005dd6641c0f506f0301b8045841b8b506d106c106b106a29e8348,0x3be0518840883d0024064d083b0ec4506a3bfaf8de0c81e8c542405508f1fff211c19c6032019aa211a13dc1282699fc0c80840083c81258ffa0e64450692d6f908c036f0ce20d97a11679c8451eedcd06810643ce01e083ab1c9fdf422442203384421c763b5e096441fc4716e320ce2bfd1a10c210a4a84208418841084088,0x4b7a1384be426c14ce703250cd8109a09fdfd61ca09a0c3251083107c00480d3213244506c3bfe4260425c3398028c335c32782f98282680523ddf028c420841ec97993620ee20e820e244506b10650c0291eef8146212c212a1bd09425e8471e422014ce500a30cd60c9d0be50a09ac76b537fc54180a47ade84988491ad091,0x42308ccf1007a108610a83586d4258423c33b876ff0cbdf55ff0f5da84a82c66768efdc3eff83013c429c7fd0a6109410893ddf14cec35a14a1bee1eb42900c20428c15ff95533a40c203364428827f7f58fc384a08a0fc1840842083e9aba8509df7fd0780283a91141b8f7bfe1667406dbd0a03dad09f3d9aafb5874278427,0xc3718bafb29a758d99f87b179b539df18b013c42dc7fd0b610b53da99f621687bb2166009c4bd0b20533e82fa08128dfdf028c42c497a160215a77cdcdf2ab42c45404f1d2c0b32c8580abff6700dc59d7215e00883be3f50ae23f1a15a01e819f200dc17ce390980599e407dfddf168561ad0ab0de8551df425c42a4f0b4240,0xe02f4342cc8e3f5f2d2110190c519abc27e2c86206430c2fbb4fe430809f834288f626ea84386faa286082b7cd090d01ac43008fabcd2fb7ccaf42fc802a3e68406a17c334148d605b085e88e6eaccdacd013da178390bb058b37a17421720bdfd7c85906800e80a8beb320a083602bc742e073ff61769a314cfd0be92df642b,0x7ae78c1eb86868afb89a8668866002d8865886506f1a18017a00b66450c13542fc42f8349ffaf195e05e802408648cd0c83c05e8680b6195e8638863005e802588611]) (by decide+kernel)
def stopd8_44:=stops 48 [0x695f38bf865ec6324503ce8084a7f10c34d7fc3212fb7f9940cdec63281e74fe21b7a05f60a50cdcc40282d7200403408434bf86056af61930e10047a3409d5fcb23f7884349a97f388c16fdc8197b183a6840bb91013ca011e809d4fe598218718c1b7a02000ffb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_44:stopL8 stopd8_44:=stopg8 (stoph 640 2937 [0xe0548ccce97f58409e2d3219821922b80e61a02d804f068b04fd6385033a11db850cb1982c61a260e120b142cfc5ff21a40660298f1a8650864060298f17d0c30c02d8053068905f1c2019cc8d05402863809294e09286888cddc7e0d0d110c63c09486f81290d100c6a112061b9802588680867862fabc3f43730d0e10ce08d,0x851a21c21a87011809621be1828d0d1d0bc310d523f017a21bc3343744370012c436cf2bcc05e868e064f8025886c829bb332bd0d80535cccbba10da052f0c6fa1b21a3621b03807410d729e8338af34686b05fa7b90532357fa6346843508d0d519ba3435002d8434c359c686808668cc0a90bf666054868b85f1c2c19d4176,0x88e2fd097d0f03c6f21de17c0a610ee10e510ed10ec10eb10ea0d19a87488741e437c0a1b600b6180a60d2231cbe5f698a51a3016c0d8bf4f439c57f8d8c2112c608443484364f012cb21ca18d8d5e873008e9e32bc11d0d200bba0d8e9e8730ce092868f91a1ca781290d027c4390438c438804a437c604a43478a743683066,0x12f9a331a5a051c00a858d361471181040602a00f90696065002f399de0f90ea1e21bd37f00a8590f13c081069516e4fb3add5c5fac05485fb21bc3302a4349cb17edd98b0815200b6009600c83ad643bc4384f17d98b35a04f06b21ba00b62b813c1a4c13eceb7578c05b034fb17d0c415e6438043703632f98163020b18691,0xffbfce8fd0fd00ec2d1a0aa01d821f821f65380d26b43e843dc303b67806f2d6c1db0d33070d108c0be6a1f22bfa69902a1f007183b6ab9a87a9ea1ee78c1688698829b6c2d110f63c87a1e981152d750f60c08a8037963022a1a606b1c30422c0b7d0f510f42c6fd34bc8f43ccd7a9bdf680f01a5c211447e9e8790eff1b1ec,0x810e819a7ac86186da066869d8387033c084816e144043412f0d3a03423c942e807678d3829c3c011081d441c369d1062da757b51051d0ef834dca7b4df0190220821981ad440cf01901a6c193621fa0fcb841537ceda06406432444084404b5d03200120f2ba18401901a6a19343bce8471e0320751000d43fc43f8b7542341,0x4bcb3a09786a116b42ed828c0d4115ddf6755e9fc06408861ce86e97f57442cb5d03203500bf9bf3970a2bbb681d8580692dc0ec110a2d4e14410b21881a7853c682b804c802a06eb47f22120688188]) (by decide+kernel)
def stopd8_45:=stops 48 [0xe31832607557b7f3074a0bcd140280f741c52060c34fa06c505aa8549412da1015021498d30186bdbf98245031a83574082a042a11a66a4192a0435030ebd893573046a04ed3d9663fcc437b34c38c6019b9826d011680c92002294f6717f0c0b15ec22e02123f8828df]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_45:stopL8 stopd8_45:=stopg8 (stoph 666 1950 [0x5df5fa4338642487744545511403e88984f97a1fc33d499c03e82c0ff4448b7a2222220783faf53790910d4b19ca16216443c8d50ec13186a505c30cddb42631d3221c2a6fe03b4016c3221e5910e3c07686a418ee27d886619c7eb1a88614e04c86a218e2d5d9e9e30264015075910d00cd3d6442cb5d0334350c16d6ee95a1,0xa22c222803d4224219ea6d74c1061ce86386083035b0328c750950344641420c112124a5de89016a23e223c05521a8631eb4c15486b586ba88e888e088d9aa1280a1bbe444cf426b0c88b888d16a23204d63a8800684d61ad26bb4ca20b870d749093020ea088c1ea22e3bda0ea088b1ef4c0ea0ee87f886286075035a03284b,0x12d35f8d743c86586b8884c010840b7c89608959e98101112a10cc3d6a20621ee21941a08086b8053f0144a4b65fd85c4884b8144a0449cb5d040444840a24c5b74c08088928892086e97f4324e7e442c7510210db10c80d6f0a7d1123153121640ae350202224473445c0ba88d064454b4c88080f506b685fc85c406a12c4a1,0xbc89c889a888280e206bd865316971433a742705420e21e44d033b6eb0de402c0b51391d44e044dcf183790d7a11362d351352d0dac35e436d44d0012c0d13411332d3023a1af01b698913235a13607aa13478d9ba934020b43fd1311d44c0f225e225c1b585221bd685221aee0758ff8daf7bbea35d8329494ebded79aea3fd,0xa05808a288a18644f009b023bf7691440d44fc36023889f1e0f81712d451444f80150451002c057f7a6bf80b884ff758160171813482bb3f914311420d7e00c20ca80bfe03130b8b09a3114111403df0184227e0626180c2113e113d1dc0473de81841afa194e7390d4189df587ef689e06c5f7a4d10ff44ec7513a05c87b35f,0x8d8919dde02a0ae180ec2bfc148ab12a2aa5aae8aa1f051b1033ba8a988a908a881ea85108a81e7410919e543e043381fea82d8ff453c042445384534775982131d4420441c342130d8735da8500145304420b4c16686c306da8a59ac3f37d10615d4d851fe8a51ad149109e3c6c2084f81ad88a406451cf7a6c102a28c06b65,0x108b09f451b243a8b008af88af129a8ad9eb69cdf03f400965a8ae8cfc0fd06c804fb7597202ace9fd6823c1b1e171e11e67915c115b1d0478322b45be047836382e3866aba52ebb7c02412d3fb5bfd1591158087e2df7818700b019d5d0f910cf3d36282e3426ac5767428c41743418700b02d455cf55c0541d37bac7eeffea,0x3c8a364c672a2b853dbe768b]) (by decide+kernel)
def stopd8_46:=stops 48 [0x68c0518a6045a611fd034e428c20014dad0a50b30430d30e3180065a085a7b234a762fd40dd805eda123a0625036a9fc4029d8f043eee8637f065b01aec0b4a8452007dedc10802320403150f04044d8f046467f3869bb820d7f08ea7efbe617f7fd040afeffa0af00ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_46:stopL8 stopd8_46:=stopg8 (stoph 698 1498 [0x838883280142d8429820c0760c04816f916111541d3511e009015f59d438c301201b463b4e85a813017422c01a8a9888e9e980ba2c680a07a602e845a4d68af88a9088e1697d368802e845a0d607e08b384d816f457845449516609e8b2888d8697d8d322c822c61450066d280311dff01f81b42187a40710064f10b410a5083,0x918281f200f6476c9b500f911770c03d81dbe45d845d4d68ba08b996f9da301e845c816d8edc3c2d1b500acf699de1a24202a63b6321ca02a61b4e0718a0a98680a67adb6b0d162115625448037bd8d45c4369430f4c0e240ca2216e214e1068b808b788b708b688b6088f9e812022d65916a10e410d10de81201b48069cc3d2,0x8c11643a0355946d71cd18103180de228e226e224a1b5a1722136c10da731e9c1c54b63298101ccb79991803545f80bb9a2fe22fc1b585b080e670340379ccc18d12a1124399b6cdab0714067a10a9105e00730d6d83afc8be96f2aa56601bc779f0346d516d17c2345ec0dbe45e845e445e0d6df3b47ac36c68a3089b089488,0xa61b665b0c60298ce89306b7c0298ea21a53a1d61adf00a61b641b5bb42e40ccec3b61b79a1d42b60a320231e590e92a7a36c4e71d5941b66ea3518e118d1db345fcf5a6d808bc08ba00581375228a5a8c608c58646280d57489c805806991891188118715d18603b517e117d15aae8daf11853545ccb428c208c1956554f4,0x36e48f466cd664668b519911983c6dc085e085608c808c708c388c21643b8056c36d4b7180a65a145c0014c01d8452044e035a8cb88cb08ca9a868ca0029803b0884887d087908768873886906d91932d0cc6da0029803b060005c904db96d192119107360716067c06540285d0855083002ef019918f118d118611832d43b0b,0x17ac0c0693df3a33a0be20bd078303d446a401a446a0d68d39ecd467017c0f0bfa068d31ad1a511d23e7ff3fde0688469046800991a305eb11a2006939cd58f81a20dcb3580d21bf030223422340233e233c7abba17a0662fe86a33a23385c41810dca35f8be603e036ec17e8088382896066607c06dd038c1ac58512b005e3d,0x57fcdd50a80028da86aa5cd08dc02dbadd6fa368235e20b21ba8195a23706bf236e23620a8db0ffa36a3a8da069ba023660fcb993c8d908d892a36078d2f80e8235e18dcf11ae0df1b9c6bf6a6e693ff7b467c17d4d68d681cf283e8d601a35678e26e601c5cf291a511d1aa11a03c8d1864678345f405f31ff0dbd1a20d17c8,0x5bd1ca11c90d9bd1c811bf11c711c611c509be3c2a38823861ba0ca1bb81802010e1382138210de47c06e11c2011611c111bd35a380237e0bdf376c0410270037eb0c10411be0da37a6b0e8de08dd88dc0146e8e68dc88d89e951b611b01]) (by decide+kernel)
def stopd8_47:=stops 48 [0x2b4d30326815144b2a3c2008f63a04eb7b2cc7f58861a6078d9a9bd9c6306d650831d0c1d9a1817720c78404f2dedf7a9dbed88fd7b7f91ccaf6ff259b40818db0ae2846b21660861a61c63061460295840030636293dba0498a676e8156c1a18a63400fb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_47:stopL8 stopd8_47:=stopg8 (stoph 802 3074 [0x20ee20ec01661bae6b7ff3a63ca36102cc151c911dd1ff27a3b820e81bbe01663ffae3da0816623b66b351c10ddbd1da11d910713cb526ef00439ef99a0371ac06e11d811d711d611d511d435a3a6022c191d2069d11d106cb11d006ca11cf006e011611ce007821ba47348fa3982396215a20d620d41bba00dc1bac195c16b,0xa054220f1bc404b21bb023d213f59a1f2a639ae4687a805f04b223cc23a3c61a5f5a90e6476401d04730472c470c1a6c57f91a635a3d0009e4a8f389a3cc2162210421023ff9f9931d56b4d1e5004f254790151e30dd07b107a0c0423bae4a93013c476c470846f8d7ac0b311e211d602647841a7cb4da3c023be3fe8ef06a16,0x2788fe0ffa3f623f423d421287909b0de607a935a3f27b35df408c358747e047dc0c19011f611ee0547d4efa3e83fe8471e37900640376447cc27eb0e1c898deb9fc0c808f388f200318ffa3bc23b86b4a39c1bcf6f91f2036f0de30db7a3e27b5a3e07b379a39a23887b58701e0912ade8f788f712a3da23d877d09b11eb11e,0x9ff47d447c847b042c8425c37ac06c03768d718d07301cc698cab8fa1eac1420d808f408e8f29ee90008ff88eb014724d7cc3bfe8f088ee9a928ea035096851fe11f410960de80c0507aa2de8f008e9969b47f417befff515ac69f2d368ff08f5884a86f386579c857b32b0477c1a8047000d1fd25effbb5a1a7446fcd619000,0x432243033300e81a6485c37dcf181a10df6121612153c6f03421bea0758fccb000eb3c609704850d7ef1be804b824266bf05aa24241bc6fb816a86f99e4844484048387520f0c9068395014838483cf241c241a791ed10980dec3dbfe106c0f241824166b4828482406c037a41023fa240e240c240a24082406240423dc24027,0x5e6b49baa3d27922605375b348b848b436916091589150914891409138df4364430437f001d037ec48981759a1c0741225122400980be8e608e5891189110af352210d2fa440243e4a03a090f08d78648748b6a2ea8fa17e1bf424341a6c0b60d3742f86717d235c016c24383a90d9e44bc44b836b6605b06fc9ac3a434016c2,0xa091b86012c34048123d123c03860d3246c070c1c04245471748628cd5e08e8af48e0047437c657823a1c022452331eb448ec359a47424722470190c701250e000cb139d22819f1948f581a46e781290d027c48d848d448d048cc04a4350c63c604a437fce7489c347ac0c8f50184fc24642462192300beef3a18404fc1bfa24,0x1b8013c1c12249c245a243e1a86586058c38182fa4581a8f68284be9269e37924c0be925891b89250924892409238025891e06029849184914f246021b6219421901c0a014c24882486181217d22b121e0de2a8c3d788f608d801f248417d24112403c0530702091f9a926e24c574108891f06b523902110e030d93c7ae15e89,0x1bc219a1c181964604c515c450f6223de2364015224a278bf6b3012c44d02fa4b624b46b0a4a224981c161a917091000549e2fb34964352510be92c002a06813c19257125605d2550beae92a003986a1ba219821921c14013c24a613f5a4a417f0a629ae2695c7b011ee11b10204f092885f48c4324a0249e247a2ba47424802,0x3858306147002a092f86a27e1b011c44f80c0543c08105f0a4c0227c24be00a82ba1e278e14010209e1d602a17d312d2bf3f8189125e0d8a6e70980c48606113d70d5e49747525c006e387ad7e3848f2484247c24642]) (by decide+kernel)
def stopd8_48:=stops 48 [0x10318ea33044ac04ea8403158e8226c063b033a218f046467b3869b9820d7b08ea76fb6617b7f9040af6ff20af41c630058b022e819544b3a3a084b08c2c04eb07bedec435b2ceb7b34d6ce28a3063a18cb0622c2d99463c281e767b10daca02958201416ba100c820002b4ffb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl8_48:stopL8 stopd8_48:=stopg8 (stoph 718 4702 [0xe1e358749bc03b049b894d49b4e70a4d824d6181db3c03789348b3d181db0e1d3980de6c48a103ac2fa4d424d2795ce1c0549a00e542f80de24cc2ba4ca1b6a4ce181150be0378933015a28c08a870d81d7cc06f36a42df499436b551c343fd26435ea645680783c70c9b9293189311e31c2e0a93081b2002a093005f46e8c41,0x101460711065604fb405412811d57e7e701d8570ec04a009405412ba5749fc0ec03884779d27e127d127c0dd75a50eaf3a2a4f624f424ee4a07606a4f224f03bceffdfc39d0e1f127725d61c39d127625b790146a4ea73ba11f9534ffa4de1a0349281d824d02f49bac35ce55d01d824e824e622340349ad2721271127000ec0,0x949928132795d2921de70ed438981fa5222520251e1a6f251c251a019a25182502251625142512251000762ba50e250c79269172553a56e95ca389403344a144a1049e849c02e9427c03487d1d1eccd292a2826dae87621c4805d0ec457a8de74a0cb412f15c03b12820d755da04bc388ce72e90347b2352434a0400ec75de94,0x43fe94e12a5361b9c663fe4f9843f9e0b084a687fd299087e35f8e323c04c802a09350b52a952b5471505d304f88afcfa1253d013217da283d00a81bac7e94c0d14a38e738a41f81322bf80540d1fa5302b9c500a93901dc89330ae5f4a5c086962bac4b452940d7529639cbe03797f0d2c389c4a5449ec0a4e22ba528251a1a,0xab35a54424fa2854728005d09551ac0fc12a9022b09f92de950893e095409538a1d1ca600c4192a63da81f81c9e0f6a65496f471b81621ce9500cd02a4a70b7c1a54a2548077a1c6c3a1a546254425424a1de894f86a075e406929b032ff80ed2d012c40692a0129f150af1c6801da17d29e129d35974e13e81100331ed0f058,0xd40a504254982570e561dc090ed30eae3bdd4a044e9327b472a8ee148a182a67bba029895a02fee7ac30c10f74a944a004fa92b30e5307b83124b5a4ac84ac44ac04abc4ab85294fe80900e5212ad12ac07b731a4b6a01d8301205a95d782952093f8eaa4a8146024039440ebe66598e987b632242951893f00280a0d180ba12,0x8e77529688968096781f259c259a25982596250a1a4aa963007c9cc2965008c86a5922590258e5fc1190e5912c6358704644b14f72a5882586183cca00005e0c96109608960095f895b8103e449843e914dd35a4ee89fc00f912be0c03d895e9e4af0d695d895d095c895c094206d36c0f90e5835874adc304403e44ad83734a,0x3782e96e86b52de3997ea21d7cd2dd12dc12d92a2943861272e96d2101cc0ac801bc35a1e61ca096d896d01b34b64f5fce5c12cc12b90054039412600be69a5469d25b0043090e240540d31ab46b53c52d712d615ea296997f0c24396c4b544b2c4ae02f852d40caae7e4b4c4a1832936d856425a4239806f00eb0dca0ac8396,0x4ad0014c30696b094405d36c26b500a67ff4963844183dd096f9cc06f12620f24d4e6934a4ea8e5e0ba809fd088207b92d26e24a5a2ce8203980]) (by decide+kernel)
def stopd8_49:=stops 48 [0xe2305bc90286b3045a0b2084348711803257f1c88fc6120d42020452868b0a031fde0818ddf27a4704167d12da0209babfbf447efcf0fcd0104e947e587e486864e2100c7522c8896b0104d547e387e280807dafefc31fbf043efc7f123a0625036a9ec14ebcc4020dbdbc10f98c00fb]
set_option maxHeartbeats 0 in
theorem stopl8_49:stopL8 stopd8_49:=stopg8 (stoph 343 4613 [0x730a564251624d824c624942482704a5b40ba5d2734f4b40298609803b05d504ff8974097389730972890885293692029864b90014c4b704b684b5ce4901d84a2849ac492436dfa94b8ce96805312cd12c812c112ba00760c120ba909fe12e212e13994a4852b4005312891d492031bf42fe0c0533a5a748840c3dd89701ac83,0xb7b5bc6b41a638da4bcc73bb41a638ea4bc8e71a5e45ff9fba5e258dfda5e03839b8fa542e41db5d64bbce6ffedaf54feadd1abd7e7b8dca301f073b45f4bb8d6906010178376b9ea7fa5da6bd4c97609759ee7e920b015b12dd12db125712d41d4a30492c302b67494964895d9cdd2080a625d4192b43a4a08a1d21eee80a6,0x7a51bb7cb6371dbd8bd5d1ab2f4bec4be83d699ebec0632c0271eab94f6ad774b940692c7bd39c05587c5592f939dadaf087c31ba843e711497c02861752f7005312f50c10f9c4d5b980a606357dbbd79eb725ec073028018dd7c182807154eb830828071741e719828f35f1828f38ca75830a5ea6be3fab746157cf77bd64bd,0xa7faef0b74e1a91c5bbc2f80c17c1c3d196e5bf75ece3f41af12fe29eab3f55d7940a7bedc97e82a5f81e747f56abadb0b08a]) (by decide+kernel)
def stopd8_50:=stops 48 [0x1c883259d8c250d4281022961a2c83280d0229064a05eabd8624321684020106c189fc4035d8ea92fb100c76640c8e0805ba0106bf84753f7df30bf849d7b7fd040afe0af4fa718c193021498d301ae80c34048a063506ae81874046a04ec327b10868df04d9c41518683ca8210d1022c15aff]
set_option maxHeartbeats 0 in
theorem stopl8_50:stopL8 stopd8_50:=stopg8 (stoph 445 3715 [0xde3d305130413033de982930e8f2fe6fced3a38d7c7a6041bebce8d1301111a2d04b43a284c00b3a3de016607448abb632232330ba43a2027c767404815b3ace9edea2305a0ce84aab8b06740150f5d6039837ac88b9681cc13a3a7fa97f96b38e9fea5fe5a68c2400ff60358445835a4293cd8480460239edad8fd353d5ece3,0x261c1bfa98592a23801781d321bdbede81781ba23607c01d3033a757ced30d03df0e97130c130b19f95b6ecc19d874b054216c54c28e6686765a6f46140e95053439a2d4c1c6754d808e6bef9d84325b676610c874916d52bebbbb08644c2437b7c125064c204c1cb424a0e910dfd5767f5a6753063c16d87480e6d5b37f7a6c,0x50224426285a052075016cd7a3de898a8e77b465800a43d4c50449ce7681481d3e26262b375476c65711210e9e05760a18eda9e3141430c6fe0d12013121311111f0c74e098816c6560094130f2c64becf40943c9869eba6447802503a6c3772e856702500c9c76d4e97d1e982d80e9a1ccab7ef530c111d0c05e00281630178,0xd306133b7fb7303dc673224c6be03dc3a9014c6e4f7607b8ea6025b014cf25fa061a10751898a1687d56ddff9f304e8b531b0de04e83a88b62bd77766e97f9e4bf0b413a00483982741d4226322b36d26340b6e76e3bfa63206da6260088009026305fec98b82a25222464bd50cde375410d1300359ba62c5be605206f261422,0x163cdf5a64226400c48263e263c00945a5488886e3000888098e17f4c74e769d263826386bc3440ea715f5bea2561d4c4bcdcea501f92d33b]) (by decide+kernel)
def stopd8_51:=stops 48 [0x18940daa1685020106c7820631d044d80c760674431e08c8c740b760794430106bd84753b7db30bdbfc82057b7f9057a7b10c34d6ce28136c1897744baa25cd05468e83cac10c34c056b7b38a045b06d6fd54120586b3045b1fa682cc10c34c38c600c96f63910cbb]
set_option maxHeartbeats 0 in
theorem stopl8_51:stopL8 stopd8_51:=stopg8 (stoph 471 4370 [0x265c2bd9a65a3b85ba3b85ba4d1465f02f3bbfaef305f04d3465e96cdecd540d7899609958ab3f75fe94121b378f4ca897a65226060a6fafdf66e992899402976a0f7c011e26445fcdf9da99005d882ec89938993042dbd31f0d9264a7bd80c6263c264a1bf99ab2f4c904c8c37d7d8a031802506e4cd322258f2ed0281c2d7,0x12fd009426682666739827d260abf9bf3b661ad7c7a6641bebe62a4cbcb665a555c7c00819d2d4c2037f7db40e63c023898496b303989969dcded976c7aee3df8998856fb681cc4cb56fd4cc067eda60ddc99a8a862d8a5d89eaa9981ccd68090265e01ac5a0238120133d0a4f3662b42403cefe9804707632d99ebd303e4009,0x67c1193243d301284bb57f37330014c04a099e898316d3351d2326467a028099a1e9180bc133c0dfd02f0972bd4ccc9480bc133b0dc2d0133a0a57a0b4096e8d6825a266c5fd3390ccc12d25ea2a1cbfa6705b14bb83d747c113370ad35a16612f513cbb719da99b03b20ecbf4cccbf082e93c99b0cf9d987947a983099a81e5,0x4344ce0b7ad129093490dc195258a370e9a4060e80ca89a388fecd7fe76f981485a98d86f01484b345dc9e8f84268c1bbba660225012662264e5a05216f3029096693451530704d104cc44cdc449ce76d3262df435725aab77f4cc4e76865ca050c4cd831264a07eeea6867314dfc98d81a6844bb452ed268226800128267e2,0x47a6aa22561bc9f528503f25a637b7d3268607784ab41f776ffccc9a1807b92b53a61f104d5014dc0f71d4ce4b602988931e4c244ca00d34300f7257a4d4814c3e189a9802996d351019539809426a403b04b149a8829b874d145408a020ec09a809a796efe9a705060045064d344d20e69a6169416032a26961810d134a0537,0x1275]) (by decide+kernel)
def stopd8_52:=stops 48 [0x8439741d58fe0f13ee10815020b51a47350d1d1a0fea02b51396816742c196a34aa020abfea389dc1067fbefc204fa020a9fc4425dfcb5277dc7dc2147a040c951fca1fc60210d25c4389c821abfa6bc7e9ad045f09c3974687c28fe120c3bf7d12f6008d34bf9a8c7efdd0fdb0fd90fd77f]
set_option maxHeartbeats 0 in
theorem stopl8_52:stopL8 stopd8_52:=stopg8 (stoph 379 4397 [0x1535e135d0d3fab75b68dff2db656c6a6b87b77b17aba31535b1557a6b47b37ab99abd5ca5aee969ac9627641a41cac7cdd2fb15dea9ac1cec0a386b0fcde0c14724ca03ac4d5c706eec667051c936ac9ab03fb387ecf608cc576feecce109823624eab0a1842360de75a4fa7f8b29bd5d6572a604126eb79db33fac9f972ebe,0x7c513630309dc359fbf584ee4975186e4d8c09dc4d88375ef86cc5aa1d84050d969779840524ca8c50dde3ac1674d4ff071982d724da1535b0ce80c858d174f012cb00b60ba7d93600580b65998b569ee808817d3611dc268ed100837d57880449d464d7c8d5e17709b00e9bc177127d2bd35a23f0b4d7c11a455d1826e5adef,0x691875a5ad0eb49068dda02581da1108c891a95b330c2322d75ad69046448d4cd36a02320d4db00cc11b4203247a7595e9c2032c6b48203247a20a4a74da4343e13cef34915187c21bea6d6069b401fbe5e9b509b486e31423df2d7245035649345dd850883e301c69b40e06ac4d9c4d9801202ee84d94ef993640defda692a8,0x9b9002592f326e2476982bc23ca4dc071a60bd48f6ad4d70f4bdc9b7860da876c5f4db8b4c1b511f51a9b]) (by decide+kernel)
def stopd8_53:=stops 48 [0xe48a0b2061a82503854fe0c334d7d4168a094c8108697f389c8122bb95143420341bca1a941228101a0de50d4a897f47f4a3f9d320421a4b88713906357f2468fcb5a07ee034cb818d6fe48d4fcb5a83f74c81035745038502806ae698a074502a64fe2020a97c62fef04525f70b227f0829a4bf0862aff]
set_option maxHeartbeats 0 in
theorem stopl8_53:stopL8 stopd8_53:=stopg8 (stoph 405 4978 [0x3ec0239efbdf7bb3fbe0923c7abea62c209b16b66c22c53c008c19819fdebbb00ca580d60d863f7c156d86c2fd08da3eab4eff0e3185f4589d78954869c189d56dc7b5af834e0efe0ba630fc1e396bc59d8bc1e3877e96974abce3f5ade71900ca0ad18f6a5e05384ab838ed8f682bd0ef91566195ad019cb1804b005b2c69a3,0xb5edbf7ccc13b0f02358c0823db70b30c64562d9fae8fcabbd0dec3c04f436fdb2aef63d58b7476c5f48347f578f2f04d8b247d08a50a017fcb6b5dc62ebeb1b37eebef64e361f62ddfe9026c7bef66cbd8d5cbd52ac7f49ba5eaa84961881363def54c7f41b3819808567f7aa487b1c0cc1674577abc3fa60dc05a811035809,0x1d5b3fae8cc1ac8031804116f7d1ed183590f0e0a882dc7e86fe5a41a0dfc3c2c14d93c054008200470313083c2817ed3fc613043c2417ec854196878316f6570c32d00543d758082013b0def6de92ef21d0413b0f052dc9ee0208b3bb3fa10c88f7d1f57a482761e0819825b77f63fa373c0cf431908322099fa56e5f6eef47,0x53d5c0542d6fbd5716cf67008833d80b50add9fda7fa6762c2990f1005b40d62dc20221eb2aef63f]) (by decide+kernel)
def stopd8_54:=stops 48 [0x152c7f30afbfe8204ff400af5f5fe607d21790e2724601b15fd36e3f4da84d980e5fc27f1569a5dd302025b34bfa6c47eff10fef0fed06670189fc196a1149bd844d3220c55072e86b542dca081532184c0106bfbef827d0b82828f4c8389c81ae814b1fc41be0c37f5a343855fcd1be0c338ff]
set_option maxHeartbeats 0 in
theorem stopl8_54:stopL8 stopd8_54:=stopg8 (stoph 394 3857 [0x74f4e10771aa1d80672d6f9de9f6d93831de34e104e0c660c7804116a612193093c78c80c796f56a285cb10580f8e13dddc1f831413820deb228a06281e2a0b6eaf1fb667174f0848b6de1fda2ec109002a0af0110b0fd308030150208480d5c9e2dc1bba7abdad67166b1a9838ed1440214c856e4fb2bbb0dbeb2bbbed6b38b,0xb7cec3b70f2a058f504844e08321e43bb7db6ef9fadf630dbced1ab6fb1a28c47e3ab029c776c5b3ad8cd8e02396346a808e0b771eacc2ddeb8e02396f7b1808e2befbdeb3c7ab16e8c0820c165079300410ef5de383065a9eefc1b63f5b631e4a0a1718032064df08c61529e0239634d4f74c2fd6158857dec624f0ac5ba36,0x38e2dea2a402901e5c4b8b60d5fd05205450130b07e9938d138c2c8a89af03c04540f7dbd38b3d77ba3e3b3eae8d38a1557a7120fedf2eae8d5eacbd3882c0271afbb3809c7aae5453cd773938723b229c4a1a29a270c3bdaae4e14e660fa43cb4b6c63cb00bacb5d63cac7fcaabacae54528d77591493de9f97ef0edc35b452,0x8aa8798016a16570c2d403841dfebac64e484e44b22a805001e5e5ba7103a1fa0a4064e40b7a8a981a71e02900aeb2b87e99]) (by decide+kernel)
def stopd8_55:=stops 48 [0x815fc15ec97d2a781c4e41d541c2074b0418185e4389c9180bcd7f4dd8fd37212161ffa1ff60a9a0ff94124a3fdc81eeff540b2c9e09251a0aaa0f8d0aee81234139a1224ff7979774c18fe17b3ed00afd00f7478711c38249420360a0bb47f4009f4bfc81ee9ff71f68051e9fdfdde304fe11d40bf]
set_option maxHeartbeats 0 in
theorem stopl8_55:stopL8 stopd8_55:=stopg8 (stoph 538 4438 [0x4c354e70b2bb3a7363a1368efb2bdd09b4882939a1c3f2ef8b2bc370221a4e28019076c03396a7327aaeefb4612189cc8aeef8243222a57a7120fcbbd3df46603f410b0013008184e604e50553922d01d888e82062c9cb89cb01a71a7b64e540c2061393254e4475df6fa03b010311253a02701a720271c271858c9ca09c9962,0xec2d45e089d181a73e0611c89d211fbc301a408e485eb572746047227444a3fb27426bdf0dd86293a0254e7c0cacb2bedf5d0d408669ded9d0d3c86a938b2de86eb55404c3db46aeef0e9c4e74a777874e4395193ecef570e9f4eaf67780a803ca43f58e2c3577783ca00a82bd39e2cef8dc1d83a7a73a071d91fdc26001e200,0xa770583753ba15e5f059c84a8bc013b9088b07e513b213a5234ee0b061bd09db9281d6276c3bc7fe86f44274ae9d781a76a276827665854ec8953ae03b27627bd3a01397019f13b0234ebcefcaffc2940cf90ad1784144211146a9d701b819f13ad254eb0d5ff4eac4ea82f004ea4b77dd4ea0769d3969539613a613a505efda,0xc377acf8e05a96574e641fbbe3f69eaf678d5fdd7b3ba3678ed1e03389e10cfe875e278007e80de41f44460ae9d802a748075e2bddf6d4f04b03ca0fd3c02c9cf11bbc054210a1f988d3a601e50bf64efc0d3be139e1df182ce17d39d234e54b193bd15e5f059c846b1c593dc4448af1abd3bc13bb0beaf4e600c1670be9cf11,0x858cab30ddb2798076627a23acd5f1183b3200a661a7a0279e593ce2d0918011cf3ba79a469e6164f2c2b4246200a7476f97d6d3ca03fba3e3d3a788469e4802d9eb7a7904602409e3960138575f747a74f18b009c1a56b804815019c4f103278a5b8ec56b80480321f8b5d2809027882786070ed75b6851019de501d0510595,0xdb130b0816a1ffa270134b3377e82d42aef505a84f3c0134b158ad0afc8029986eb599c603396016cf338cc9e684ec0141876]) (by decide+kernel)
def stopd8_56:=stops 48 [0x8147aff00f1fc0347f805a1a48049047600e85af0fc10683104c283db42a8a06dd142283894802a101d0d2be26140dba28448c101d012734898d1fcd2fa1814f541e900348009fa08134bf86047ea0f1fc3c29ea8350d226fc815e9bd5f541a02bf4360b243ffc8e08953f827d5f147afe11d4fcc2be08164fd]
set_option maxHeartbeats 0 in
theorem stopl8_56:stopL8 stopd8_56:=stopg8 (stoph 412 5072 [0x3ad2d592f49454d549f976b4d749f97ea7a64d949f96022851409f9763d948ff5a501348f541e22cefdd1d5eccc04d19d3d221c76a7d85535318619b87b11280c8043372236740fd004d044915776f01fa46026937d5823d35b1894ee70a0847a1ec05bd9d77e8423d0c4ecc6c06d86254e149e900b51666efd3416a080501d6,0x543e74b06176d63e70b60a600818ed83edb982067a03f14e08187cd96d3d6036142671db53dbd826715814e5384c1e487cd01840472c173060150b7be0b983e64b727bacae1fac6982a813d503340502c9ea8509221d04ad18749354d14addea7a858d0140b3ac0281eb82a80f98050cdb7caa840502d2ab25a927a9a69d2f5f,0x3e84b7153e52cae1fbcc1032c03f060d4cd41040cf407e13e40d34558fa00103007e39bb1c6cf465b13e313e213e1065902cf6029c4f80f491a30a925a0860a1f3e58088021828ad3df13de3d029cb1860193dd13dc3d4f6c4f68b5b24a926aa7099c3e78b5b67099c569ec9ec0a713d8051f204f5cf6d8cb273b042a582608,0xfd13f1049715d806523555f3dd2fdef6f7f794205090a47ea61a9610b960982170fa52c2861085c74c9f81ea7de582160d6674828d31527dc7a1cd1410b07d216e661f244fb44fb01f200ddcc747d180a616e618cb8029800fc27d627d47be9815325052a1f445bd99bbf4214a89f4803f09f4160ba0327ce27cc5bd996830ba,0x13f200]) (by decide+kernel)
def stopd8_57:=stops 48 [0xeda265d063a8a13041a7f7430106ddc3b6831d38899500f1820d101f480e9c402b410680c9a7f20dbc1220ad6ee15138bfc06c7ef7cb6e00834056892d09ef480c9c480b8020d03c680ad0dfa7f1c79c47e08344c9a1585202a901341009f4bef040c6ef48b9644fe1d321083d94194a26457b11b907b2020b8290117f]
set_option maxHeartbeats 0 in
theorem stopl8_57:stopL8 stopd8_57:=stopg8 (stoph 349 4007 [0xa7f627e67b500074aefec660ad03ec02a284ffc8ed018c4ff84ff44ff04380f21be181240faf0a8913fb230f816513fa10e015fce82ca1f5a5c949fc83ff8e8df024c0b379f581f565c75bad7812613f813f72df72527ec1b97e4a4fd48cdfe3ea8f27e81812415fe302485ad2f981240fa913f3230ba0b284eb7852301372d6,0x781802816383675030502c306381f6c4610c7050103281400c8281258fb5006403b81d5020b06641f684a032010cc8754072ca0300320ff5014b280800c828061819e0fb32ca00918419e2ca02164ff84fd0326c25b0b4c3ec8753f22347b27fa5b8c3dd004814032df330f745008b79ba1ee87d88ee9f891a8024a03289ff8a,0xf723b5048f061f31cc3f6ec38d40e1c0f11e304fe1f703ade303065a9ea0911836c076662fd8bd5d1981b62c87294f43c8f3be3d4306d8a7a7d81b629c59a9ea0881c66f69ea08919f6e7b16a068e77c61300e47f75040b281e19c6f7470ebe0788359ca07167435034a7930c79df6174fe022c50301d647583d55a78eb0383a,0x2840fbc021a82a6bcec19e87dd818fdced6022c5050c7f6ec3504ce76163e7abac07b060b1cb607b07dd18f643c81d643078ee87185081]) (by decide+kernel)
def stopd8_58:=stops 48 [0xdb054c433f08997fcd91af8e548427553f86d55f0eda0c757f81da7e99f5fdff4b46bfc0e4d2fa99d04e1a0654d2ff0371fc0d420666920623f91ccd21f8c6ae0cb652308b990f97c91683fd481783c57b2458fe20b72afc0b4ff02b1fc0a47f1f2a2665204e17b5ec7ca7f8128fe04620421fc40c6ef49321c4fefee30106ff,0xffa19dc89f]
set_option maxHeartbeats 0 in
theorem stopl8_58:stopL8 stopd8_58:=stopg8 (stoph 306 4029 [0x7037cff9bcfc93f8a28b827f941b141a023c1fffe683a83228301bfde05482fd3fc605483f1c747eb282e014e780c915f3ddeb3a12107e30a0b16f1bcfc5038f15dbec6ff7de742420fc41d6f2be7bbd647b6163868c3a30fc32327dbe76ef377edd87187c61ad6c0f6082c72d1db8617541514132c64d0c4ad003d820e3e76,0x86d60f643f480c202396b04c1678a1201840502c16787e882861b7caa840502d6f3a16287e80e8fc2ad16fb1f9e3bb7d95bae97ec5019c775f738dd759df583480ca118a1096b61a407e716507c5088b6157de623107e68a86d020c01f85084b08c21f9873505c1c8450800814e283e5bda83c73b43e302a41f9417ff9a50745,0x2c9a40aa56e043ce1428143314322dceda8622860285e285c079c1fec4bd42d230ab50b08d42b0326142a14292da68e2a95b08b907f56e8c32615ba350a0e1e809615f3b71fbb476130057ced8542714262dc2070c1ce1cedd4253c1b707fcb2b6c36e7eb81a687ea010f9dadea]) (by decide+kernel)
def stopd8_59:=stops 48 [0x16918881f9081a6a0364014e8083418ba0c5fc2d3493d83651e52182a9b08353d23e1aa4010683101ae948226835490881ea014e83101969497f7fd089831d3f8a9d3f0e5a15a57f2d393fb880bca033a313f96949fec41025019da4bf854c7e3950053a020d062e831019680d740b4a52c8ff]
set_option maxHeartbeats 0 in
theorem stopl8_59:stopL8 stopd8_59:=stopg8 (stoph 524 5161 [0x52df4ef61ce02bb2ebe0dcb8d7b58a88228805b50fc7026a07022c2c7f66761f38d526c1f18a1f0aa87a28787b50ec8c05b0391029c5c6ad86a21ff046e50e80d44248f314ceb7697fab150e4702b273ada80b50adeceddedf38cb5a50e01543714362b6a97aaa1a960d5ed843550ff70c35237286806aa12a03f1eb6adaee76,0x30437c0ffd157055a5a3b6a22818187fe0a18960c081f38b2888289a2aa26010c083fec50c0b0f9c58cecdfa5aaad5b68251c1606dc30f9c28962894289206a238ed6ba0a89206021ff4285e594482d0c00511cb79446155b68218007fc8a171615dfad685528ccb288a3ba8883bb7ca218a21019559c34b7556b4e972f37671,0xa888edbbf59ced82b2528a80545315f62d9deda89607f7636e965a59a950a00246e0f10514015d876e72f543e76510c0855e5914a5148143c3100002af2370786289e2aec36e66e52cf4150cc5144b08f61ffe4bca356a2816513c3729559e827f56eb07ecc2876766ed2d14b4d2a105f03ff8747cc37c1db3452837c2d5138,0x76a310a3096a8c05945f145b39d61410ce0400c5178b6d18410f145d145c3ca2d81d574140085148510830e01c901988043c0290d42550dce3c70ea2d02f62af913aab294561dcc2ac1d62c22d8a2c918635798409314582d6db8b6b6ca1a1cedb7d63e61f7350ec8d60a515c5154064435bad6ada86a46a2b1cfd6a8aa73766,0x9e080602a8d05bb4618a2c8004b160ea340a2f154509162b75a3043ce65c52255e4028043c09542f1c28c4e63929e043c74332255e7770754d28ba079a200e0f945b770e4f0f34e7eb54671dc35d1006235198e760e0c549b7ca328cc38310051551908c3910de001f8aaabd686f0735170d4de0de0401030e4e6a318adb5168,0x67816d46a6a833c14692d53d07ad6141]) (by decide+kernel)
def stopd8_60:=stops 48 [0x411415bc7f7fb0e4afe5a95ecd564213b29fc14e0834ee1db418ea284d7f34ea3fd89d52086420b7680b2a0665048a80c542daa764099a0cfd7f18b9773031af86651e0ceca6c2026630f8053a020d062e8301968120a276c84275d00a7418bf832c1ae9ec29685794820afe69b27f7100bd405a414eff]
set_option maxHeartbeats 0 in
theorem stopl8_60:stopL8 stopd8_60:=stopg8 (stoph 562 5226 [0x1403ae3d6c6adadb45dc3622d7153bb7c1b1080991aa76d246dd83d310122db2bce32088c7a36d833e2c5eb86ae2a3067c20225bb465eb8aac7fc756eb5bdb080ca5ad0c284040689b046d9aa8dc740a208078d536da3051008db341da0a20ae1dc6d71d5c946b928144100e1b26db4656ee4a570870e201a13ec1c387336e3,0x6d960c769229333480e11f3014c2b1adcd6b4901b1fa79d8d6f68ed932f480d03e61cee8a40641f2c19900f6868db0e4f0f682b640399cc36310182308b6e64521871a00c81050173520e34e8f38c32c3db96890160c3a0b5198c0cb0e631f18a21e46368438b00733ce9838b10152de610e4e3fab75a1b02b25ad921b869dd,0x9805c84094036ce65e4051a83e811938305c8cfb81b60a0db92866b461bb0a7c30f9c01b65b9064ed9fabd2b281203e78110c7c819ea0644408c0dc40c8848fecdceda40db03fa9b6736c34010200c51db0d998ab61c8080f961f3408f388f901e0211280a016d6d840db0598994a534ced203a63a54b80db08902dab077cb0a,0x612812c522550aec032810e64f6fea188732205418807378ea1bb0e640484373489f1065355fd45e40a430fc20cc68f442252d9ada86ecd80506a67bebfab50886a620505b30f8764190f10f29abfebc4184b6123983271aa75096c409c30f4e6d1d8bb2c862b4d4910c1210ce52e0c52868a2a9634ea996a69e9aeabf2b3940,0xc103521a6b26d84fa56a7c604b001ccf58d6825820685b09ad0ae440cc889bfd74f340960971fd5d82a223141352dece9ac279881c20645b08446259362206839b2d687362062738c2441558ff8eadc29b98550194b1831110302ba6d69649f4f8c0a2881796b098c25d2605143e9b78c0a296b4c0a2881716531845bf00962c,0x280f35b57fd27e5cbaf8c09618cd2f4f9dc9812]) (by decide+kernel)
def stopd8_61:=stops 2 [0x26a4fe5b13f]
set_option maxHeartbeats 0 in
theorem stopl8_61:stopL8 stopd8_61:=stopg8 (stoph 13 4507 [0x1e57a834a00820cef65569aa897684e]) (by decide+kernel)
def stop_d_8:=(((((stopd8_0++(stopd8_1++stopd8_2))++((stopd8_3++stopd8_4)++(stopd8_5++stopd8_6)))++(((stopd8_7++stopd8_8)++(stopd8_9++stopd8_10))++((stopd8_11++stopd8_12)++(stopd8_13++stopd8_14))))++((((stopd8_15++stopd8_16)++(stopd8_17++stopd8_18))++((stopd8_19++stopd8_20)++(stopd8_21++stopd8_22)))++(((stopd8_23++stopd8_24)++(stopd8_25++stopd8_26))++((stopd8_27++stopd8_28)++(stopd8_29++stopd8_30)))))++((((stopd8_31++(stopd8_32++stopd8_33))++((stopd8_34++stopd8_35)++(stopd8_36++stopd8_37)))++(((stopd8_38++stopd8_39)++(stopd8_40++stopd8_41))++((stopd8_42++stopd8_43)++(stopd8_44++stopd8_45))))++((((stopd8_46++stopd8_47)++(stopd8_48++stopd8_49))++((stopd8_50++stopd8_51)++(stopd8_52++stopd8_53)))++(((stopd8_54++stopd8_55)++(stopd8_56++stopd8_57))++((stopd8_58++stopd8_59)++(stopd8_60++stopd8_61))))))
theorem stop_l_8:stopL8 stop_d_8:=(LA (LA (LA (LA (LA stopl8_0 (LA stopl8_1 stopl8_2)) (LA (LA stopl8_3 stopl8_4) (LA stopl8_5 stopl8_6))) (LA (LA (LA stopl8_7 stopl8_8) (LA stopl8_9 stopl8_10)) (LA (LA stopl8_11 stopl8_12) (LA stopl8_13 stopl8_14)))) (LA (LA (LA (LA stopl8_15 stopl8_16) (LA stopl8_17 stopl8_18)) (LA (LA stopl8_19 stopl8_20) (LA stopl8_21 stopl8_22))) (LA (LA (LA stopl8_23 stopl8_24) (LA stopl8_25 stopl8_26)) (LA (LA stopl8_27 stopl8_28) (LA stopl8_29 stopl8_30))))) (LA (LA (LA (LA stopl8_31 (LA stopl8_32 stopl8_33)) (LA (LA stopl8_34 stopl8_35) (LA stopl8_36 stopl8_37))) (LA (LA (LA stopl8_38 stopl8_39) (LA stopl8_40 stopl8_41)) (LA (LA stopl8_42 stopl8_43) (LA stopl8_44 stopl8_45)))) (LA (LA (LA (LA stopl8_46 stopl8_47) (LA stopl8_48 stopl8_49)) (LA (LA stopl8_50 stopl8_51) (LA stopl8_52 stopl8_53))) (LA (LA (LA stopl8_54 stopl8_55) (LA stopl8_56 stopl8_57)) (LA (LA stopl8_58 stopl8_59) (LA stopl8_60 stopl8_61))))))
def stop_x_8:=toC256 stop_d_8
abbrev stopL9:=LevelN true stop_T 9
theorem stopg9 {Wp:List (List Nat)} (hs:List Nat) (h:ab9 true stop_T 8 1487 0x7fffffff 0x80000000 (ofL [0x80000001,0x200000004,0x800000010,0x2000000040,0x8000000100,0x20000000400,0x80000001000,0x200000004000,0x800000010000,0x2000000040000,0x8000000100000,0x20000000400000,0x80000001000000,0x200000004000000,0x800000010000000,0x40000000,0x100000002]) (ofL [0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,0xfffffffffffffff,7]) stop_PM stop_QM stop_C16 stop_x_8 Wp hs=true):stopL9 Wp:=levelStep_fast (nx:=stop_x_8) hs stop_cfg stop_l_8 rfl h
def stopd9_0:=stops 48 [0x421a4b89790e2724612904aa04ae03f23f805ec127e790726c4a0529620b2084349712f21c4e48c17f0c8017b049fa44060a1248080b35fe52e5eda06aae4fcb7a1a09092e103a0c2c341eb5c8d04452a2e40858feb8172fb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_0:stopL9 stopd9_0:=stopg9 (stoph 842 1487 [0x80661c4022841fc8b37c0b0856b85f4194adc022841f04d0203a0c81ca6404509c52dd204d02379c09a197404509d2f2c9549b390114b73e04d0296e707c99f8134080451d9c87caa39f138ba4812732ee726f0be6587dccc1270b62022842fe201140f8bf9fe40938ec8150100d2107f2e02a0296e91881273ce29452714b17,0x2f9ce72ae7394c0c42a3ae09c07f769575d3853cf96e2011420fe452727e5dae1493f2dc022841f20f90b94fcb270a49f0114274bc808a0bf83e9f96e20f94a53d252dd9ce7bbacab2d72f02b84bd772a59ceb9ce72e0310eaa8aa55ae4c04c34f9cacbc066336271fca580cc64de73816108d24d62058425e9316736cf81610,0x2abc1c21d263a6df2d35d26e52d5d913c93187d5e0d00ce1f2540663208880d00d1779137da83401848ae01382d40453d155c34834058d77c25d8a46d3804e0b50114f7390f91249bb04be483b8414cd4db6d3a526fa90f9115e9642f905382042420f9785f620a7008484924d25d26921fd72d5a414e1d9093644ed4ee4b3fc,0x6e4429543ee945b49f0533520dc85a87dc0331ad21ec90fda0228687d0a45f420915cd4dbec6ca02281f27fa1048a9008a785dc41f044416ce1f0114044467f8954bb409778afd331208894137122ddd49f0920a9d92f4ef0444cab187c0450577f9c44d11b571460e119019816088802281f7757ca2faf9983841b4cba87dc,0x887f20331118cd17cf8ba4ea420a58912e01986098ca7ab602622682414b33e53627040662f26da53b93e5243d189ca081081495682b01a403301f54d289766921056046901985c9366db2c34cf482b000cc614db527727ca4c43d2a4e506d05600fb44a5011457d2aae236aceeb2bac106e401981483e0228033046aa2faf8d,0x233c45e5b8b3907ec294adc98538b3ce22e0fd971965bb0a45ca51421809d2315bcbd91708605893bc528a47f257cfc945e32f5dc56556fa4fcb70108100826bc93f2c9d60194f53f2ed2cfa42f7d3f2ed2cf7e54fcb27008a5440660ea51a42a9368aaeb2417000660045090a54a5a08b682e000cc107fce201140114052c2e,0xf18f1b72b62934db3f131549e4da0f189936eeb604216fe48a41262c948ba69369645d316495a62c9948c5edb51748c5d2ef2b4d957c7cbb73677e246297e9665b104da12406132cea6d28490144d71b65bb368bf11708902e9349b658448166d]) (by decide+kernel)
def stopd9_1:=stops 48 [0x164108692e25e4389c9182fe19002f6093f3c839362504580b944f086861a87bd05ca1abc342dd05ca341e942ff82e506360590421a4b89790e272460bf805ec127e91018284920202cd7f05caa5ec32e3f0be8075805184a2cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_1:stopL9 stopd9_1:=stopg9 (stoph 714 1722 [0x914964a727e580cc254bc497a46f4fcbf5da4bba3790b9727e59694852e52297a4e4fcb4097092ee8bdb72e37a7e59e496d46f2949a24b9a96e28fcdb95640ae12dc2ef123a93166c56855414b76720d719b4ba48d9cfa42e40d71694b08fa5970be7393790378673696726208b3c85c81bc2d2c846591bdc42e41202b0569bd,0x9929a89aa9302223bc18a32a866ff7575b4919de10119b45bbfd25784041a4cba9bdc1010c936f6e928699e93787d5f4e6f0884256dcbbda211085d22b804e0b5088456eda625c40229ee726fce7dd1044cb49a4a24ba4ca4dfae59792241131d5293364cd49bc85fd9ce72a96731f31e8b80c40fe712ad4a60279faee2f48df,0x6fb682e6744de56de31fb9309b41731225cbd2ac6f520b98fd2af32936869989b69300cc5a0c98024046f0cb25225724d83263d4c349a626da40662d064c37c44a5f4355d7d3676d07e014bdcda0fc0852a9bdc293c1f81d251c8d2126f0fda6f4290930576fb1bc3e126046f2b75717a6f0628174e6ff7e27d22c18a1ba5d78,0x1937a5a7c2780b226926ccb60210254bc13c0404212cac2fc55b65d882481592de07242945296e9039211bd2c1c93399640781913675e29781c9320780e34bd7f880f008de215a3efcf819932ee4c28b97bcbc0cc852c74fbd68af4b70bad15e170664f14a294b748c40cc9e97ebc4e254241c315db8522808a03865a46f717b,0x22214aeff3049a5901084a2fe5794b0fa7e5810864df6a52fd76d2c804508e213b131f8cb69549e48aad2627af4f9c42e528a2e12c051945704b03bd131d4a34a44b3fc2e528b94c23ae7fc8ab369509e7ba5ab63894fcb75aa900826453f2dc6d52ae4fcb0210cfb50194b38d5a15c9f96042052f85cdca153f2dc6d50a4042,0xb404500843cacb2071888e7db157e21071820975b8a4155ad15038c165226cb5219640420792952b926709019867aad14db4c992033051155f314bb2c517f0b694b0ffa1f97c2f2c99ddee9648]) (by decide+kernel)
def stopd9_2:=stops 48 [0x351026f06488113242059afe32b0fec2c63f824fcf2feffa397f240b34fa590421a4388c1192204f08992124e5fdfec32feff6017f049fa44060a125fc166b1776b82c4fc4ee1a0f692c823a06fc341253fdfdd64046871a89e358ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_2:stopL9 stopd9_2:=stopg9 (stoph 816 1911 [0x956dd32e1a6225c52dbf36cbb93f94b01743100e47ad70374388da4c52c805d01ba0adf1673906e82017477bca506e8275c2f554adc5ef0598c8bef208019ce4c52dd20598047cf5ae0598cba2965d2c12e326b7e652b7c59ce41660a599d2fbc816609d9733c52d729f96e2f794b915c0e78e97881991d2c1cf09def963cbce,0x13bd2667f748bac55ed66cb3c80b12df9749d918bdecf02c4b7e69dd20f26f781626c75a59ee2ceb40956902c464995fa5d9a9c09333f4245fdacb399722e72054091e782781fdaa55d64cbc29d777bca5bf293f2dd71aaca4fcb717bca5f7e53f2dc4a96a52dd90390ce7215219579e7e415c25b8b399722e73cf02a00a902c,0x2184282d4b8c10a10d33932faa90f1255276f49055afbd9fdee9022002f22bb5beff3b2a9229134cf809969033ca49be9776a480a311356fc984b3f318d1b9995ef3133c0cf2de4e9189a7de0678912cf37033c749562a65f313652ee74fa49b521ea2ea37b7e59e4e0664f79673934c4da7ca59f9d6bd2e9205890532ce4bb7,0x76726ca41643da48ca96caf9dba0b21ef7891895a6572beb5a4f55d6760b0046017420d2a41601aa65775969ac90580227bbde026002e9dd2445583d7deefbe3d5d9574bdee20440f7914a34bb66924e8cfd325351208816d3a136c7d9244d18177093a17dfe30220645bbef2769522bbc44ff5de8c21409d160880cfc9bde75,0xa804493efc80ba1a49f4a54ae482a03e4b8a2a34e4d24df482a0648dab13a3e291405d05ffd247511f529807209fa296ad926a3761a34ac49fe82792480ab64aa089bdecd2ecb0174670300a29ce92429df25d13bef6899667029a0150100ba659d0254a4bdee20344576748ba7025c1bd91a81641df780ba174a84bb7090134,0x7c6273b95ad120d0cc8904ba6532cccf17203ec74bc466781f6547a2e974999eac54bf101f611899e07d8e918bccf03ec68aa4d2667aa74e97e9491c8fe4ae5aa5aa396be4e3b1e7a9b52cad95493f2dc03905901403049c14b23388041152d7e424e093f2c9c42f967f56626aad956805d0bdee205400174159e5518f3974c0,0x68aa6742640ba65a14a64ac4aa13201135be765b8629131849d4bb2d68a1622a074c2b7c696e2b5be409589adf3a46cd8adc89d4ba156056aba8bdbe0ab024905dcfe99793be552f]) (by decide+kernel)
def stopd9_3:=stops 48 [0xb208434871182324409e11324249cbfbfd865fdfec02fe093f3c839364041a986829a89eb80824b0d03b602341c14358c0408464881132425fc127e917f1c8ffa497f8141771138fdef838c0fccfefec19e7f1968f620166ff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_3:stopL9 stopd9_3:=stopg9 (stoph 912 2007 [0xc388750265087408731df5a6099421c896e21c40370748703c437866790dc01b83a4368621b067f956a710d601b810d41886919e06e0e90d0188673ccf21980370748650c4320cf55a9d2fc1890e90c6185d9e43101890e90c2388600ccf1707c02170b10be10bc188552dd52174e6e909e5a42704258607c02118b777301c82,0x225c225822542250222096440043b04499df22481434608911c9f9602d043f83ed04360432043004480a911e6a5196e223896ff223422307488b088a0ccf05702224222096e221c221822147488408830ccf220803e8748780c4408440043f8cff495529c43a8621f803e8f5a43e843e043d843d0603e821e496e90f010ee10e,0x818208a808a705808e77c5747e2298f48a5004b08a40c0ff044e04fefb81fe088a15b4883087a08a33be4349ef7914411421140113e113c4a44e844e08eff2268224454e9c072002e0441043c8ac87239e437043304311aeeef91360a44d0e4fcb0174015821e021b42194218447f7226422600140222456440843b8617b9d6f,0x802c60c204470ac8ad08ac08752c43f0e90e210d610c65a02e9df74197089f0899004d089719832e111a2b690fa588743d680ba3a0cb9df22a022ac54cef2809a7ad6ba4550aee834a113c4bdf2260013022585706942230548a93bf690f858873086a3def75dfbe0c1044e84478617bf1830411162b0154221021ecf0b82201,0x465846504648464046380e88463046280648e9671533744620a916c6a064846192c8b408b108c208c108c008bf03e45f045e9e086c22f0548bb08ba03f6532c21b1d22e431170024e07dd2fc2916e07c8b60c4f7116a1168594cbb4522cc3237445906ff48b13dfe960318458045786061022a0efc64571cdd30308114438c44,0xcb4f84a411d611ac58c47512b88e9007208e81db5be239c01c82398b11ca2a472047181290471003912c8e12c2918811c02aecbb11862a46f846f1a826a5a5988b53d074423749552370236cd48da08d90ce91b003a2025c7ad960e8846b846b046a846a12c8d300c91c6047c2348234407442340233c03242338b48cd3c4660,0xfa11f811f64b23e87060690476847192ba46c846382999f61245b82e45904ff385d1ba0fc47c92e5548f80523dcd48f608f508f439e7f2388564630e22f0d796ac354eb118a2a9f96e75523d07008211c211766bcc9f96e5700a4fcb01c823cc23c823c4d40652c45d1e90620aa91e0588ef352791dc11da00e4188ec005d3d6,0xbd5a48b84818464845e9694346245867922a3812725922802401226122412221220121e120633c0d208f60567d74921c121a1218121601a411dc11c84ae91b41190199f5d248582e8b5121478c48484840cf0348b7920e120c3a4828ec9040c4818cf0348979204120253ba4800191fe11fc1b5034823d4159f61270d3355a91,0xc9061d24a4976233cf7aa4940cfd65924e124c122e120a3b23e0223c355482ee11e011cc2b691b81198181102aa45b7c697924a124833aa491848004910e9645b049084901ebbf02ee123e1208123c4b311967be5e48e80bb96f5b2c91c091b027508f72567d6484ea11de11ca3a46d846506ac92468240c67923212301434f,0x201aa245541ca09350934093308d62c46216f2c932007208ea2c470046e846a060174a892304b4a0a76a91d211a611805a49886549021d700e433922612103a4740469045f8ef24c4775240071a5a7e580e41260125e33925c6a49692ddb11a24b047c3117c7aec9071d239cb11a000ba124a19d2408f5b2c92c0ccf24ac24a8,0x4611680e412762b2c93a0931093909380925093709360926091b1524502424072823e475b91]) (by decide+kernel)
def stopd9_4:=stops 48 [0x4b283b11c8e12097a06740421a4b84482068d604389c91922022418b468262899212feff6193d2225fdfec02fef7a093f7fd3cbfa43f5fbc90e41a4648817f7fb0cbfbfd805fc127e917f25b16f0e68fdefe601a502ef7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_4:stopL9 stopd9_4:=stopg9 (stoph 896 2364 [0x947c81a000b81a4a64ab589e7b04eb81a03bd24fcb4c9b30480824aa96a5996ece6596432605f936415c05f2dd9ce45f931640e900653222fc2933eb566d385e492590194301d215b6f16406505f93640e9095900ca0beaa4cf4d5834ec87381645704f415be9667041a11840005e5e208341000217cc499c1068e90bc8ce97e,0xfa0f31f11404c01e60fa552b4c0328d12f12efbafb7c45372893e901dc5296a90200037804342889bfb6e410d1a260378d88be9b81bc1d4ab6a74b34bf49b5e06f00329637b4bdc80f61c6e3f11759b481860076254b14b74b3fc403800619901ec2f4c061963407b3d88e445d6612061801d8892b92d12cf17f640700b219b1,0x24ba55a1b4e3554f52f5fa01680bf0766c4ae42fc0a5927c80a12ce542fc09caa7e581423a59805a0ac0208696402d19ccaa96a59962f71008212bafcea42f4fcb7181b108245b1b341b10f2656893454da02080d8803285eb85869b3a11300328b1a89a41202681130812a80ca364be4bbe540410226080651c2fad358c5698,0xa4a4813a65d2c4901c067922b462c8b6fcca5927f8b20b68452492f1204e91132534d3593dd39c813a65d2a0901c0679207462c8b6f254a5172b75f47c5c9f6f8b262ce65ce6597b31fcea79204e8992ad2d532b84d949acdad785a2ccb2747cb3960903406a9ce739ce40970a59655967393fcb274bcf2d7c8a44fcc4409709,0xcb58bd4dae949c8901145fe81fd33691342f24d28c428b97be22697098f83fa5f4abd69e09f4921685e697e5517cdaa3f2fd747f528498c9d2fd746e9609a02fcda4c936532c816d32e973481004a93d155482da604e54ef4f2492746cda404e8ad2b139d79557594c94e99c9314bb4809d0a598adf6b2d3294b3013a4b3102d,0xca4adf1025c11b52cb30bca5bb37afbe93f2cc492713093553ae74f949a593a531e8bbcaa7c2490a2965bb2a4805a2582cc1b3ae55e413cd32f20208ee65969e49b31b56cbf174d34cbc9b5e4ee63a7726cc4d6bf22cbe8c64ed4fac457b48ace7202282a704127120c70e9026811bc0c71c92a91940228c1d4794e97e232b22,0x80104b33cd994517b4bce13193613ad32fd837c3ad901682fa8d272b4d1ba32b94db379d5aa122f829569a73241be087a564fd4b2cba32b2ac5bd0bc8c02096a54af4aa4351594676e2493bd252e5e75cda8524154b3894c9969bc920e8d2825c67311b8e412e0a520cd033850598976fd8924a34ab4998a5ba5ea6226326ba6,0x35edf0104c837013ad20104d7947979c12f891d89e4a7480b43b4da4a55b69dc9097c2a2a598756955097c4fbac02d046309b7d69602d09130a95236a5d9cacb0168016]) (by decide+kernel)
def stopd9_5:=stops 48 [0x3d2225fdfec02fe08bf48792f9a4648817f7fb0cbfbfd805fc117e0c13c8401038b03b70108692e21c4e48c910226484bfbfd864f48897f7fb00bfbde824fcf23fea45fc182396f69f0e4fc18e1a0d98e4681c280ff1c82597f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_5:stopL9 stopd9_5:=stopg9 (stoph 1001 2645 [0xc8b903402572fd00e002381a4cb6697698a9909764041336ce7208c052c041005a08deb5c0d50e9644926c8082035415be2ce720d5040208ed7e404101aa080811d9c823e1640a02583a219c08f9902802ce73697811f08d2c5e4670082164d96bc811f08ce20104cca5af2c99fe408f8ec855a0b906e07481c908de06e0274b,0x8b3ed79ce739ce55e73904f4c80b063482282ab4ad57c490944751234e2ce739c8b901c001602e956a4529b4f055455ba50d12027a1fea265e94f3ffa75dd907140104cdb39c80b412b33804101d91c462ce73907644e901942010496e76bc9507642727e580ca3a554b5ca9d52dd9ce739c8238655e739057096e2ce7208e19,0x19c6e5af6fcbaf6499690104201c07fef490f4eebdbeec80820100304c94c7ee490d44ed7e7202f190200a8dc5525ca61a6726a2581a3675e6480e0734fe4eb22e805e009d17fa27ab72acfb5e4c038190178ce75e038059017826fe75e6520380a12c92f530d2b8519c59d75120381853b13afca405e009d16da2328db050bb,0x21151012ae8a6ca732485d7b8c1151f524654bc95a8ca4a541c91da96f5c5d1a15afc81143e4cf4d74e449beb4b3146020002282d7900e0204a14e4dfc24080087a2428dc9fa022805b46528b2ae1a8c46e5af2c81141184994ebdaa40802326726da55d4c6e0209901c0716bc0803827fa65e4451b92f4a9555bf5185428c04,0x1346f81dc6be2393344d80411cafad6aaeb101ce18b3601045698e9039cb0916d4dd5f55a90b44a501ce10aed780822a5f51974e9a35c9500986bec099040221af269f5525be0991192aeba6fa762458bda9a30a099190104d792e490beb880a23e8132098a29ead8c5ed2d17546e3a85cded78bf9d18454100820bc52548c91,0x8f0ab46060d81de7b889180410b5f153620140719f5675d621796bf34520208ff23e88ce0104b460502da1e3b10110a29dc920104d7c14818011d45553a63d3bc6042599d9010458dc652d7e66274a49cff2268a5a941d11c615195e301807719b6bc0410d25825bf3137536a82affa22a899a03b8010454c4a3469d35eb98a0,0xe430b0a59637d04f190c0c2c2b7c696e97918bc17084a8bcdbcd4b0b847485e4674bf104db202086046823c9d7e40411225625c2612411a2ba55ed4965c40d585ee051a324a8a6a046801682fe804105ee0519d5d3d1df568c0e4607780208612792892a92d930135d20779ad24155a531b2568a7a03bc0104306ad299f46ea2,0xbbab7aa58a562d732cff9718da6db1a4bb312e976deb4a62569ac592eec652d283231d22905b45663ada511329b4b2b1a8ca58d113c81061dc8f8809d2de5934bec6fa0830b194aca30df66a322044f71a0830ec445fd902749552d51f27f48ab78f3ee3ae08a12eca80b427e5d805a02862224696df0bc95c850c101424b17,0x16fb514a5ba401d82cb77203b806a0b924d8d18ab4a77201d8281a8167c401d9914077323b1035040948900ec366a09ace40d410a49b6a3154f4ee403b0503502f0b93ed2f0076645cea06a059979f007664d1750350c890480764a62d3eb437e1a8c8a166593824acb9f90170d72ce405c]) (by decide+kernel)
def stopd9_6:=stops 48 [0x8023fbc871392304f08992124e5fdfec327a444bfbfd805fc11e46ba27e15b3c8d09f4f2340d340ee9e4685e282353c8d05ad09b6bf8837d20ee51a0abafe695fbc8713923024828d46827a9e11324249c7fbfda40cff]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_6:stopL9 stopd9_6:=stopg9 (stoph 867 2985 [0x28ad4c959c57ef52ed0198ce732de26da8c54a0f44294bb4056332c1e028a49b6a2b5e8d9015416df58d25aa4325335202a88054655a83c0665fa5e0154572e522dc19769640550b2ad27b50a2f6fb514a59880552c52c2be20249b2a3158d4ee42be1c25e240770f0a886b3690076224a34e4d91d70c9c49d49d1452ed200ec,0xea62a6626c27324adf103c8794cb7405d06fe0647258c4575c02e86d2a53c126c9a4a84b04ba4c24c94d54e348650784a5d42cc5437e84f191867efd55120158b3ae74bd36914a5ba02b059ccb277954cb36405f32265bb9015857924e72623f8a52cc03c85ee44b5b14b2f739976c94a295ece731152907840198c9bc0f0959,0x75a56963cbce3a94a9849989a89b69ce9ea922a8700064901e700412591d495be2300820c5425aa6599d1520208514fcb01040194b02bd6c92d6c02092c2941c2fafe8ff9329c9b2892c12e530d32d3493793b1214a040d1589c402b09ad4d3437f832412dd68a04ae480ba00ac70d4596896483c800ba7448d2c1e4005d19a5,0xf03fcb56692a93cf709d776739cabce727f01705c2aa1a96e2cd8959734e51fe5ab789949e4a64a84b95700b408162b700b4038200b43ae26ccb6f8ac4ae41c108b9a300b43950168070422e28cec838000e467267672ee736f81c008aaa700e43b6c8380114f4e2b16557f900e438a5c8376010864c0dd84ef01085b6206ec2,0x69aab4156200ec7faf4bb952936f9d9b00ee2acf547ae4bb74293aece7203b931a89a49dd4cc559359d6992b12057801d87653a74c926d7013053192cf9691ed8cfb5ba4057801d99ce5d02bcc9b60aa0579d138a803b18caaf6a5716759949f4815e00761bf4e35254982d12d52cf547b505dc59f6b77202e059cab2e6b2a20,0xaae0c14cb4829400aa2174f75514dd4987ba2d6f9c5eabeb100aa3a51d91a5afa8f7e92b5cf5d0f725b62a8a8d2127405502f91924555c5285f22bb09f5ae235adc830a2f4a074d555bd46f280ee16403b0e24ea556e9809061401dc4029e4a8c931bd34ba3dc19b73974b24ba5a2a2b10076030a304bbb46747b72e2461c1c5,0x250a5625b263a5c2abe2a305f876c4abc4c72b817e27a6e27dbfd58922e948f761014ef1878b3bb12467158805f095cc766f29ff2924eb9f8a578c3a3b9017c09c4229309751a4d2542711ea40791c569404e053427115df4b88dd53ed9d549b13ae28f57671029447626950908294394a1d402a8da55d35182942b9749526d1,0x2ce739ce739c80866739e796739010cce55a7ae027961294500862814ded39957d5605598d7595cf1f741d841c041a30d719282ce659393b1655713fd5d9c4ed817e005f0d]) (by decide+kernel)
def stopd9_7:=stops 48 [0x2124e3edfcc0065ec1621a2840014a80ad0d10008e00148d5a009fc16a82714fc83494111a037d0b20840a3a0a95209280e54349712f21c4e48c101a286bf429ca04fd192204f08992124e4fdeec327a4445f8200bb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_7:stopL9 stopd9_7:=stopg9 (stoph 1237 3270 [0x511ee73c7e03204a85902b49c99e9cebab9cea59ce409533cf7e9809d78f5605a85ab42adeeb5e78fbe0ec40c9611fc959015a3a5ebca49a3ebbfe580ab3fa175d323f92b202b474be7ca48f93f92b02dce7ebc7cafe567352f5dc59ce739ce739ce40b70ea4f2404f081a5468043169a79a9f5ac8eb2bad6abd5ae78fbc6739,0x91c82ad78f5453fe79fae4e296af39c80d8655b94ebf7481441b74d6547b52756f55c3511f0113a10860fc4655e720361af9e797b4ab2964e4f27f56409599cabcf2cabc698f97aee8a6a3aad9a9591380fc2123815c244eba3e34a67fcf3c12b01790c4a02b8175d32714b5659ce739c810016d4c3533d50c54535aad6c15c7,0x81881fc95e79faee04e0955ebe84ea8e51d267f2565cf031007a09647fe794a5056b82ac2b9659ce55de493549ebe448fea124acb9e51d272f54df5ccd2b22801f9497ae06219c80b8673af512485267f95ea68ae4abcfa227c1f90ceb9d492b2e7931499fe5bb39565a973cb39017020aa3e5ebba49a96ab84af06889e07e30,0x75c9c52d59679e712a92d130d3453993e1243d149460d0180259545578b43820327059c80fe73d5e75cd0a296e2c80b8102542b2293e952970994b5f30d36128eff965f3dd3e576f4381832685cfc80b86412a11258a408e32a7a2491a2ba8b5c0d1118a02382714b563810326059ce5594b5af1eacdd53fd7534ac8a107e625,0x5123fa1492b7098c9a29be9da9206895a2928c1a37ab3ae77d14b51d7b952f9e0720384032919cf3cba53a5926026f273a7da480a23e89ea2ee8d8a3f80b842b55055695ecd12ec0e0e0ca2679e61395647fceb9c9452dd94725649d2d525af90170b29da9477fcbe7ba92af2e870606501e265a79eff9470509e32787f2e796,0x97298c9a49c0922428b5cb202e041512d4acaaa2ea8c7a32e8d6a3ce8ff9964e28b6805c2b7ab36bf0a26945647c8451042303f383b183850348032a059571d3553813b93f1248573dff2d6b5f750b2c70909e3298072002e19579cebf3dc09e1cf95527ab54732a8e7a0170cab03902d707bc9647f2d7cabcf0544572c91f9f,0x8e1a0a32b85127fe7d94eb95b4ac0d02554c8ad51cf4a4468fe4acb9e5ae08a12f202e07fcf3f2793296be55565ed6a74d20d40e38ae580b8658251cb9fe5243503e216bab2ea8caa4739a903a030c5ce81f109be2581a02b7027a0e180cac2f4977465d1cf48251fc70b05195401702e796b938a5abce4824f24a0a4b9e595c,0xba287e93d2c85024829669d2272814d6fce470f05e5e4296ae08a7d404909fd30d52cd5c144e1047d03f4038785e68e4405c2826e24aaa566652a7c522b47f9771d5f344e08a9fcda72acb9f1525ae49d2a7f0448e793e480b86b92aacc7ad4f3a4428feae59264bd490f44a503382b31e8d9a473ce910a01c060a819c09bf25,0x500d617cb0fa22728c9b845138c11fc187eb071006930aa5527d9013c27ff3e2ef9bd5fa9ee89c508fd3c027852dd2310bb3fbeece739c9bc04f1ff2cf7fca852a340278ffb3353654db54555e744e204e1847e047d86f1fa81a442a9f6404f19aacbfe578d64c46fd62e34880491b1f14a293a46962e5a93c0921ccf51a98ea,0x76aa8a2cbe89cf0d769c71206941ea69a7c59301a600de58de034c6228d01bc1c44769140d31d2f0b80d61672c1d39d550500a864f44e40480061fb4030074806b00a21d2fc59ce7c035845f172cb3cbc4af32ed40358e0d52745fccb27162d44e3847f861fb057fb25fcf806b0d2fabc5cdc80d617c85c225901ac2f92bfcb4,0xf17cda4cf258dc4a24fa7cb52ed2cd5018c3db55d53ba1d13a41890307f019e39b11934d3893a522ea9e0318748c5917cb3359f513a2589021d1fbc02fc00ec315ae97ef00fa11b498807d0803b09db00767ac56baca500fa14b7166f44e8162404747ee2df7807d09224262b4803b29dd3403b3397407d2c9d36f98ca01f427,0x10bba0b796978ad2173c9f454b4740b78fb558956e45f4ba2750241030fe25b4f14f82d21dc999e1690d053e7420999f64ba4ea5f259da03187c2abdab6e4ad1a89d309792b27627cc]) (by decide+kernel)
def stopd9_8:=stops 48 [0x64a08a57b2c8210d21c460bfb244c93832f609b008b00c90229011e9065e0d7209ba09d202112061404ac135403ec7f2c8210d21c46080b142880a54056a1041ada0c6d0525a4085af6590421a4388c17f648813c1004cfb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_8:stopL9 stopd9_8:=stopg9 (stoph 1099 3672 [0x603446e68d747f533930e260cb01bb13d522eb01807613a56b71581d6c744ec84bd84838e8fe8034e18b2e807667c0b404600ecc82d03ad53553e6c68168322e01d97d56b544ec04bd04830e8fe66a49035e304a279624cd8540756eb48be094474b3906f4202c030bb574ff559940581aad13aa120a187f201bd1d217cb3f3e,0x42205a069289265a902d07298099c9b0934d6816837957256db46747f60715065a03cd3f1328bb00605a03130bda01d84768e8f6a10194444825d5a9778194334b94d3bb653952ef03286f2a16a749080c38a032c8ef9a7e245175c0c0ca085edf11b20f3400ec1007664c0688b13762eaa4fbe17b4c0689635dac9c49f7c2e,0xa8e91885ea05e9004f3cfd205c801d9a93e52673687172d197021a88fa145da0205c801d82fece403b009c19e44539cba60270c8b95a5e00ec42952966968935a04e059b09d092f00763c4da1a45f2d34536936d3a526da66f6809c33f5d13be6403b2e2adb289de09090c3fb83b2038b034c168cb60e6e724fb491f449d0bb2,0x3937e73e2928b0a2c69dba772804f1ff906b0bac32b39ae5a89e409e3090e090d0de3fc85b1e8fb2027920565ff2e4ab261b042378beb024858b47c42812415f94e913d00b986952de5e22ca8b8a2e682202783173e80921d0a8d2affae2689e2090c07f832b1f164069083e42ea9e72a80f500692f9ac9689e1090b03faf207,0x23a3fe0b12ed3e201bc2f1494680ea6aa01bc56917c0698e900d667252d3ff5335663402a1de513cc1220187fb01081d201ace29e49cf8b39cf88be2e5b539c94745851634f8500d64af591517f3d75113d0167a7a2794243c30ff41149f4f8803b33913e0b787a2a4fa03acf167239b0f254a2d442341d2310e800e7e01247b,0x2df481680c4c2e01d84770e8f6c1444aa58a4a8a86aa87a244c8e916fa40ca09d17f11b40f3600ec10076640d1162492eae494b5e26680d1217aa129d1ff8ce6026c27252d42d5bcd7a944f604bf04890e8ffa017e007618bda7e273ef164ca48d917ce5e27124f514d453d415403e999da8b39a2c80766cf5e1513d612fa122,0x9afdea50988089ad96eb85c2e522baa8a850b942745e599d2cc4cf1774a5933c5fdcbc8ccf173f94b748c4e678bc0497351555948bc5205c801d9e2cb3c88a4b3902702cb249788ca52254a59a5a240770aca2b6a1da0270c951e113e41674fa00ecf7689f1091408002126326b26f2422552912bd25454355a8d7bd43ff91d3,0x2e083852dd231024e07dc2e528a6ed0b93a4606642c6c200417960ba99f5a605d48ce8a910b98b6841753211b3a01d8315883ba047d6981dd232a74b7773a2c6435be0914277dbe09148caaaba15d74b33bfdecc52fbd9fe3f94b772cff7bdd2e5e5ed49d2333dde97e07b848db203b86b41ee22aa2a40cf318a46d09888aab6,0x8b1f098015748053c0fb05133a7fd0eb80c385b994281ad2ccae528b1e09fa091708040c2e0d699b4914a21d402f46023c4165925d58f56e4c2e648902a803167b2ed85ceda05509229d2ec3ab4b1d2ce900617a5903542b7c40511ee4c7350bc83406a95e57075694b277a58e04fc048b06200817ccbc9520f91c144fb848a8,0x808f258a2a48cdbe7a8b21153100c0ecc0cc2011e64c26c512634900ec449529b6e264069d95ab9ea2c8030cc0017015498da51a65b40b8022642687b73ce80ee445d40a8d2bd5ad432f806d0e9649d4a448a06d049150f3879de07104adb9038858ba7fd15a6038894ead2a74b3a8a32f00710ed8b26d028831d4fb907d8946,0x3390f94c7459284ff048c840406f9041cb9a8ad2c8c230bc007c5d50dd16a389c45ca51426c0ba7ab48a0007360c39d013612ed164813fa1230100e22941121742aa5fa1988033832d48a067059b6639b64d259e89903a412]) (by decide+kernel)
def stopd9_9:=stops 48 [0x5e4389c89030434f80d88783482d502ad025b04050108692e21c4e49901ae1a061a646812283b54c8d063532343574c81050108692e424d407139424192808684e348187024d008d013b1fcb208434871182026d0922808b0cfb]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_9:stopL9 stopd9_9:=stopg9 (stoph 1015 3654 [0x1c400ee1efa1ef801c428d4e6d0a7bd87bd07bc87bc00710e9ee81ed215a79e863d80f4c7b787bb8b13dd83dd43dd005505229d0aa569cdac8289821d20282b4f7302c3148a736ad3dc83dc430b9ee01ede1edc1eda1ed81e49ed61e7a1ed41ed2293406a8e7552b569ed064747b3850007b307b29ee4144ff848d040486217,0x2819c00ee1f1c1f1a5a7c607bf87c587c507c48a2d1f101f0e77347c3050207c287c207c194b56474501848d8405804787c107c087b787c0003b87bb863db400ecc9ec61eb65aa353b4b56454602e03dd831ed811ec44b681701efe188ef07b81e2e80ee1946a73680da1d3dd43da823d84140da0f7f1d236c1e74409779efc,0x607684fa85b427ca1283b47ad3e5474c7cd1606583e54b1f321f3001121e745a62f27d40cb07cb92ece3e58a5e808905e48e862034b7cef2f04de27d4e850a12a8eff04de1f2a3a2fe96677b178a7ca022d879c9af24fa95d2d46f1fcf9325ba7c902f3e44f6bdd29f203a2f967c784f3ce0d49c9f539f4697e328b403b847b2,0x4c55b9451412123e114818810080f0fb30fb2259f6238fb005cfaf1d3eb83044627d42c53e7c088c3eb457cef1e783eb03eacb42220faa1d01ac3ea43ea03e9c579822213fa1663e983e78579f4a4a2965142ee9f4803921f461a58b9f444bcfa10fa0153e7c3e78011422818173f9f3a4b74f9c01340f9b0ce17b41da2c02a8,0x8c0bb002a87e2802b168bc1760fad2c7e216cc7dd07d487e187e102f205d84eabc1a3f04a5e8fa52d3e888cfc000550fb90c40aa89e5531529f426514a860aa8674fb80fad0fbf0d69f7c00960f7258fbd0fbc2d08104f68c7dd969f401f741f721f5c1f5003581f701f6e1f6c1f6a5be3ed001ac6c930459e42e9ed03583a55,0xfda0fd900a23df1fb001821fae1fac026c1faa1fa81e787a45051e03043f4c96e9fa40b9fa21bd2dc7e807e79e4e685924410a24606087e70aed3f343f3037a5fa7e5928a79d9a93cbc7e50e8b98fc91d94d4bf1f900aaf82a70fc72d31f8c054e2734abbdf1f8a1f801f5e1f5412754ea56535622945481102273c63ee0976b,0xe3fb0cae8a0c2c4920453842a040a16fbc05f063fac3fa80154f271405f07f487f40ce42982c0b53df1fce1fcc1fca1fc801441fc61fc41fc2010418f3d322e79e96fbe4de80a21d3aa5e808232aa282c248c310261fc04b3f7c77be670288b4fde3c2e9c501443a954c55b767ee87ee06f7c11487ed96985fc11489cd3ab56c,0xb7c46e061e7c082c3fdc3fbcf5d779fca7a7ea828c0846eff03681ff61ff400aa3b8bf95e0da099d1ff218ff80506d03fd88cfee004705fcaf3f90f4c7ea0301919fee1fec1e7e26f595d141a5892508a80855081500c500552d3fd433a5fbd69fe8017c1fe61fc618ff20ff10ff000550fef0fee2c79f1697937a02f83fb496,0x493068c2098802a87fa16b4fe719a4c7ec03a887e59e8c0e04c7a004985022e00aa52d5955142219dda08b802a87f8163fa8b4fe61d999a4fd70fd0253f2018180822e1ff8590020d6a00211e020000f7478fe32cefa0239eb00aa03100bf931a3ffc3ff8b41880ffd3d3780552d31fac1f9e0c0a059dde64ca85f63082c3ff0,0xf0ceda8069284d05a80802a01c59d17a01c18e62020e12ca74bb695a17902e201e0562201c3a2ecf0ac44b69d7a16d24a01796670bc540345492da574ad185cfe80612dd402c17a01419c2f290ba0125a2f4020174b69d6a962e05a82f04c43ff0401cb661740184014f1e825a620826225d58e8021e451424200600aa52b4,0xd04a0320523bd0281db3bd02735571e800d02615e81296ba0cd88120af5777d9023019b129a405457eaea04465956579902110201d0828407c5501e2d300f2203a3bce653d4aa820a054050b3a1a038203620347a29cc80b8108203220301a58babaa02e202c202a20281cc600cc0b9fd0132580cc2024202219c2e95d582681,0x40bc49ea5405c7426e102e102d3db502c1d017c04a040ac779902a2c733094502500a80b195d144059]) (by decide+kernel)
def stopd9_10:=stops 48 [0xf105b90205048f3fbfb0bd9fc87a7b15f835e808238691c3808342df835d8078c8e02b50d82070496904b0381bf5fdef827c04725fc3a61fdee05c1028f060697f08e8fdef9801273fbfd0409fdfe82bc2f21c4e48c192075403a40bcc280403dc3c7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_10:stopL9 stopd9_10:=stopg9 (stoph 955 4144 [0x8c59b3bb40fa983d4bb5c59c9622ac2070274823a0c5e76e9dca1708e8c168b3809851d206c74bb550120ce5d9a71fca5e4d6b8575e88c56cbf124994bad5805166e14461258115410b410340b835000aa5b9312490b94bb38a63d12e930906302e8964c42f7cd0318007616e4166c144413081256125410ae3a40c99964e217,0xead2fa685203beb4950a4020997d6b5d0488a776cef44e9e8ac3e805f0b3b0a2529c1221db7895663d080910efbc9a8e4612a748245a71878b48cabbf158805f2c0b480318afb55f3305a4c329522ce896cee0b48afb55f5b4bc4ceec405b061d2cee405f01c8007910da76f151be570aa072075d9655f4d072048fad33b31b7,0xb60bce9a47a8cbbd3e544070006d842f29a8365c445311206d82f39691aa32e74f7501c05f34ac0db0be105e496861da01aac0380296e90bc11f3d6b81923214f82f29651880c91b18090a7c1794b237e914a5b69e8a0648bba8829f05f29812e1517db2fc6fd6a65b69e8a0648bcabcca0a7c179881d0719258cc859d0a40c3,0x2843f05e620841c709633399ce4f3a49e981a7f2b07a0364ce45e498041003b5038d8357033302f03640484017cb100f2180d90adb788ca662407905e76d243465ee9f6ac0680d90a5d9c5ed517c600f20bc92f081f0769071a06ad066501d008c8fd7affa0740f6a8be2038405e49706207807407485e0510674bf1154c8481,0xbe81d2cf828a8333f3e2038cbc931b54cf038c74806b3d89d01c67e145f38e967a1452199e38f03578e97e25486ad4ccf14882cf0748c0e88cff5b2c95a6da5d2168d7a333ca2802700a5ba40b30cff5ae18bbf108b434c5136845a61f429649b4a04ca19a02f803c8ed8a5887e0be58346165326c24f9a4b6987a80a8b0cafa,0x3002ff69d1e4829e8778cd64b25a8e5ac7e8b410a2d19e3b603900358833500790462cba411729ce924a8e1ac6ebf9a2fa82d0030e3e4a3348079002f86b7d2dd77b827c00be100ac3a031993027c1274afb17374636945a26fd1813e318a2a582789a631962f417e9fa517d23a59f851586678b901c63a5e9a6b16a038cfce8,0xa6928cc942ce80be04a85be017c0950cbea599c02f839103368e9782d632fa3258143e63ce96ef09cccc291c592aefd4c4121398e92eb47ad101803bd9cd9750a1c60600402a0ef889ba20601352402200db141d117546cc633581bbd1fde3a7b241e21c7f29602b19f5ae672975233a4469051784ef72a56f8d2d9c81003260,0x304b05ec060c9891817b0bba77d8b980be669454b842c60bd802f96d0d446e83d18df547340bd19a50ae86ec17a1db687a947a2017a0cef9b69d1eec017c2d2903a4c6965a6fea3aacde8bec005f0b420a2e09310822076d072306b2066e008b0ce8122166d2f14b27599cd9950a1c60d4802f8b18890495483527bba46cbbc3,0xead40720c4cff5b2c9eff2fa901a300ba33cfe52c05d099feb5c2f0874f5a2f0874cda9d2dd2fcc178e4c0ce0021878b36a0430326c2fc8745ecfcf810c08aa17b3c10c0bd9a50218193417e23a2f678e4a0d663a5f838905f35a0e2432642fc0745ecf17b7df49154eb3f36a565f782f3f94b7485ecff5ae5485ecfb7d9a519,0x38400ec40e99e07085ece680e1003b0b440a3c0ccf1ca01ad474bf4b201c854b]) (by decide+kernel)
def stopd9_11:=stops 35 [0xef40bd4062406d4014e8083418b8846862032d01ae8169108e08a48d044d018e819d108e08c89fcb1be6810683150349fb41fc816748d02c5072e0686a686b5034277417b8fe22e2be1af00f17b]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stopl9_11:stopL9 stopd9_11:=stopg9 (stoph 715 4288 [0xbba053aa854a32f401d85eb045c68152da17422e28ea2b5b280c6177465521b498d148038fe52d9e6277d6b9d23a4b00ba15ae322b5148d6f8b481d96e9fc87b000722d2f3da2d1c1ca81467301e9005f2df4b33830d05e7f2c861a677562488e520ce46774183803b85a3051f06678b81c278b3ba038400ec2d1428f4333f3e,0x9cab756f9bd75335012c6614917640650c002c5ff85a5852116f6e3c812c014210bc806508dcc8230adb633b11db42a1cb01467502ce080562ccf74201344a9430ba1008601e42b4accf300be03ae5be346914a303ae68745fb12dd716940e560ce8582608dcd12830ba2846e166495a599405f2c620a98cfe8b49252618f3a5,0xa46954d178cb4293004b0a5a605220a83a400ca214c605084624c82b47702d90104cadf4d353cb4ffd04174345acb80412d1db84174095951600b4118ad0194b037e14940082118b2295b9b12c74abe74106fcce680a125d46e366e9c09396927a029c59299aa72e9d9a7d2a6fa290c02582962f0194237ad7014e67203287d3,0xa807e148a6ea88dabd01260112169e148c00fc126e115c10ba104e0e603a5f807e3390224849e60499e2b01122014a1d36b542d040932d02242351156d4a8093223d13694a9022430082d38291424d8e64130397968cf20ee067233b0102849553f2855e2b527c11542d169a014211bd6cb07482b1014266dae94ac09540d03,0xa828ada9eb6ca02444a95696c980901e43010b16a2148e1270115e1882b08290932339208c1dd0b633d9ee73593cd628ad5315682726cb49136729300c2d4057990500cf40272012600ac11b36818a640550ade70eada4e820629b05184b4480aa5ade30818a24356918093336536805508d9cbc68ca05acd66b2ad36da3b292,0xb8408b0ce812215b9b14f402f9b12b724d2a12605b0ddeb369498c2425147404882f2e6805f3f27fa40910079127a5aa9a4a76ea0fa345b517d54f554d66d2f16e540488602803c85a90524049c84580620b020a8ccb2710eea0e620d720cf80122764f7495afa79249ba024430bc80792d11d89649d4b3750351a24a89aa9ea,0x3414d002a846f6fb414d002a82f24ec3105e3a5f85f602082f6c69e9a8eaab5adfa95808218fe52c04105e5eb5d9d202d0a8bdb0ad4d1cd569402d02f315bedf2a580b402fe2c6ce9d4a44ad4b24db8e6ab4a302fe70350d36ac920b416d8cfa02fe01223a59b4b243510f4612b5366ae9e2a346941022cdf29ba68a405f2d1d,0x16e002f96f82dc37da017c96670e660cfe3d]) (by decide+kernel)
def stop_d_9:=(((stopd9_0++(stopd9_1++stopd9_2))++(stopd9_3++(stopd9_4++stopd9_5)))++((stopd9_6++(stopd9_7++stopd9_8))++(stopd9_9++(stopd9_10++stopd9_11))))
theorem stop_l_9:stopL9 stop_d_9:=(LA (LA (LA stopl9_0 (LA stopl9_1 stopl9_2)) (LA stopl9_3 (LA stopl9_4 stopl9_5))) (LA (LA stopl9_6 (LA stopl9_7 stopl9_8)) (LA stopl9_9 (LA stopl9_10 stopl9_11))))
def stop_x_9:=toC256 stop_d_9
def stop_d_10:=stops 35 [0x160201a1705e070720c0320807809842138fefec30f4111fdfd803f821f9e09003040e0486c1005000b30b002e42a1282e7f]
set_option maxRecDepth 32000 in set_option maxHeartbeats 0 in
theorem stop_l_10:LevelN true stop_T 10 stop_d_10:=levelStep_fast (nx:=stop_x_9) (stoph 1033 1487 [0xba166a3712679d4ce4e40e40b202e99c8bc151339172bc9733f3902102ce45cbc0ab1902102ccb2349179e905582c81086722fcb3f20621113e17ce739cda59cbb209c002b042fcb3c0c405f39b73907a020158217b3f20f419b4b32c815608245f3901982ce45f20620033059cbba242f903102c80cc6722fcb3f20ab05e17,0x4b54b2f68b203282fc98b209e8032992e937249474e204f401582cb3c85c0d005e59ce739ce720391928967c84c94f5493940a885901c8ce45e07210530939172ba996cf2cbb9333c813c1d23673193dd2e204f00158c8bf3917039067ba4607bc2015821783de65dc9885f2cf07bccba59302a2134b3e5a65f24e739ce739c8,0x2134d3f525451bf52d06a2c81420bf26c838e640a10ba4c5051af52cfea071c0158cb3c85c11405e59ce739ce7202099ca84a948be526ea7a27aa4a5a35ab206805901040450469489cb3c889ac8b91cd4e1796658bc8ca40d00d241143202d04f92cf979c8bc1143202d044a50b96739ce41143390168ccc45ed12d533137d2,0x4f5159461d33d01a47a938a53e85d5fa4beb395bebd9ce739ce739ce739ce7390570e8b3480b83c4d04d14f94fa490f44f516346451b947cd2274955275459ce739ce52a57261a76276a490a2ea8eba472b208908d202b05193917e59e4665645c929a700ac1a4e63a658bcb241d33f39ce4d8a17ce739ce41803202b07927d3,0x7531f405b802b042f202b4c8b83643a5e30bce483645c49034e93d463d185fc0d9002b042f202b4cb3dd230458100ac10bc0b705e42422c2b27da5d2628c1a3659e2e59ce73902dcf8904bc4815a4a4ef4807678491945ad18746d533d18ace739679015a6403b339cb3c5c0ad0b201d99c8bfc2e9520568cd361201d9853d52,0x5e217015807301790256039866d67965fa74241cc3b249bab725bd1c142f41a91ea4ca944a1705e42301120bcaa45ccf53e05e40158cb3c12b3224179392497a0224412942a17f645e59cde4ec492344e515d46bd1cf47f533d3ca02dc01dc2c815a324b34e45f39c80ee654254a692702485ab490a28a8cba36e8f2a67a614a,0xe918a4ae944a562969a05e0172c9217933f4240560993a2b5d6af10bd9e59cd9490540da99015830a8d2a3e290da482939a53695ea170878235748b901410f047516756a414657a821e0056085e4cfc8b9025664055322f509179e9f0904ac21a8aba01543268f2a17a3149852894ab5025616405505f2cf2a4917e57cacb7d,0x554e2d3b34f5d025416405f19e2fc8b91159556b2ca516405601cb1d204a81783961049a4ba42f94896a925281cb0a8a32a9dc9d3487d199eccd3694e453b54403c8cf2068c0158c825403464449240791da62a4d6d3a9242e4750346145462500f22654b856722f6469aca7029d2a05e0ce45dea71248ba05e001583368dda4,0x12f45cd1e1402b082522349a529f4b0533d4e053b74f7d40340af0cf329c8bc8056322e4ed656aacbad4d645e40d9842f97899892ae81b33202b080d2494667b614e5d3bf4f8d234ad495545f51c14eb634e653c14f95043400ac10bcb22f96790254100be33c5e712992cd3113413693c13fd251d16f46cd1f549052914c353,0x144fb490b44dd15546452e7466c69d3a7baa02a85281860056099e42f9179294933cb25d28d2c52565242e59a09c09dc9f0920e888a23a89da2ee815a32965126d4593b68056111a4d285eb052f94c7533d4e053b74f7d40344612ad3113293693853a13c92445]) stop_cfg stop_l_9 rfl (by decide+kernel)
def stop_x_10:=toC256 stop_d_10
def stop_d_11:=stops 1 [0x1ff]
theorem stop_l_11:LevelN true stop_T 11 stop_d_11:=levelStep_fast (nx:=stop_x_10) (stoph 20 1487 [0x59ce739ce739c82b864056339ce739]) stop_cfg stop_l_10 rfl (by decide+kernel)
set_option maxHeartbeats 0 in
theorem stop_L:LowN true stop_R stop_T 12:=lowSearch stop_B stop_l_11 (by decide+kernel)

def T_raw : Nat := 4554616783274785408
def wit : Circuit := ⟨[⟨.or,[2,4]⟩,⟨.and,[2,4]⟩,⟨.and,[6,3]⟩,⟨.and,[2,1]⟩,⟨.or,[7,3]⟩,⟨.or,[10,9]⟩,⟨.or,[8,0]⟩,⟨.and,[10,9]⟩,⟨.not,[13]⟩,⟨.and,[11,12]⟩,⟨.not,[0]⟩,⟨.and,[5,16]⟩,⟨.or,[15,17]⟩,⟨.and,[18,14]⟩],19⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 14 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 14 ≤ t := by
  by_contra! hlt; exact tooSmall_two_not (T := T_raw) (Tp := stop_T) (V := 14) (p0 := 32) (p1 := 33) (p2 := 39) (p3 := 47) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 12; exact stop_L) h hlt
end PEqualNP.Outside.V_meta_128108__k14

theorem PEqualNP.Outside.V_meta_128108__k14 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 14 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4554616783274785408 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 14 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_128108__k14.upper, PEqualNP.Outside.V_meta_128108__k14.lower⟩
