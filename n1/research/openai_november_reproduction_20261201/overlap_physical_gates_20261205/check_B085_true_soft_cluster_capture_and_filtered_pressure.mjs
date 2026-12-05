// Rational native two-plane fixtures for the soft cluster pivot comparison.
const abs=x=>x<0n?-x:x,gcd=(a,b)=>b?gcd(b,a%b):abs(a);
class F{constructor(n,d=1n){n=BigInt(n);d=BigInt(d);if(d<0n){n=-n;d=-d;}const g=gcd(n,d);if(!d)throw Error("division");this.n=n/g;this.d=d/g;} add(x){return new F(this.n*x.d+x.n*this.d,this.d*x.d);} neg(){return new F(-this.n,this.d);} sub(x){return this.add(x.neg());} mul(x){return new F(this.n*x.n,this.d*x.d);} div(x){return new F(this.n*x.d,this.d*x.n);} eq(x){return this.n===x.n&&this.d===x.d;}}
const f=n=>new F(n),o=f(1),z=f(0),sq=x=>x.mul(x),le=(x,y)=>x.sub(y).n<=0n;
function det(A){if(!A.length)return o;return A[0].reduce((s,v,j)=>{const w=v.mul(det(A.slice(1).map(row=>row.filter((_,k)=>j!==k))));return s.add(j%2?w.neg():w);},z);}
const T=A=>A[0].map((_,i)=>A.map(r=>r[i]));
const mul=(A,B)=>A.map(r=>T(B).map(t=>r.reduce((s,x,i)=>s.add(x.mul(t[i])),z)));
const id=n=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>i===j?o:z));
const plus=(A,B)=>A.map((r,i)=>r.map((x,j)=>x.add(B[i][j])));
const scl=(A,c)=>A.map(r=>r.map(x=>x.mul(c)));
const sub=(A,ii,jj)=>ii.map(i=>jj.map(j=>A[i][j]));
const inv=A=>T(A.map((r,i)=>r.map((_,j)=>{let x=det(A.filter((_,k)=>i!==k).map(s=>s.filter((_,k)=>j!==k))).div(det(A));return (i+j)%2?x.neg():x;})));
const ok=(v,e)=>{if(!v)throw Error(e);};let cases=0, withE=[0,0,0];
const vals=[new F(0),new F(1,64),new F(1,12),new F(1,4),new F(1,2)];
for(const t of vals)for(const k of vals)for(const r of vals)for(const b0 of [2,6,12])for(const h of [new F(1,8),new F(1,3),new F(1)]){
  const b=f(b0),ai=o.div(b),s=t=>sq(t).div(o.add(sq(t))),v=t=>t.div(o.add(sq(t))),a=s(t),c=v(t),d=s(k),e=v(k);
  const D=[[a,c,z,z],[c.neg(),a,z,z],[z,z,d,e],[z,z,e.neg(),d]];
  const u=o.sub(sq(r)).div(o.add(sq(r))),w=f(2).mul(r).div(o.add(sq(r))),Q=[[u,z,w,z],[z,u,z,w]];
  const A=plus(D,scl(mul(T(Q),Q),ai)),ii=[0,1,2,3],rr=[0,1];
  const lo=ii.filter(i=>le(i<2?a:d,sq(h.div(b)))),hi=ii.filter(i=>!lo.includes(i));withE[lo.length/2]++;
  const V=sub(Q,rr,hi),U=sub(Q,rr,lo),DH=sub(D,hi,hi),DL=sub(D,lo,lo);
  const M=hi.length?plus(id(2),scl(mul(mul(V,inv(DH)),T(V)),ai)):id(2);
  const L=lo.length?plus(DL,scl(mul(mul(T(U),inv(M)),U),ai)):[];
  ok(det(A).eq(det(DH).mul(det(M)).mul(det(L))),"Schur determinant");
  const mu2=lo.length===0?o:lo.length===4?z:lo[0]===0?sq(u):sq(w);
  const pow=(x,k)=>{let y=o;while(k-->0)y=y.mul(x);return y;};
  const m=h.add(o).div(b),iso=det(DH).mul(det(plus(DL,scl(id(lo.length),m))));
  const rActual=lo.length===0?0:lo.length===4?2:mu2.n?2:0;
  const upper=pow(o.add(o.div(h)),2).mul(pow(h.div(h.add(o)),lo.length-rActual));
  ok(le(det(A),iso.mul(upper)),"positive cluster-only pressure upper");
  if(mu2.n){const lower=pow(mu2.div(sq(o.add(o.div(h)))).div(f(2).mul(h).add(o)),lo.length);
     ok(le(iso.mul(lower),det(A)),"positive cluster-only pressure lower");}
  const gmin=sq(h).mul(mu2).div(f(25));
  const B=plus(mul(T(A),A),scl(id(4),sq(gmin.div(b)).neg()));
  for(let m=1;m<16;m++){const q=ii.filter(i=>m&(1<<i));ok(det(sub(B,q,q)).n>=0n,"original pivot lower");}
  cases++;
}
console.log("exact native soft cluster fixtures",cases,"including empty, one, two low planes",withE.join(","));
