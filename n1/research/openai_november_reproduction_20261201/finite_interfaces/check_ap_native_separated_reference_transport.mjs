import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):a<0n?-a:a;
const q=(a,b=1)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b;}const d=gcd(a,b);return [a/d,b/d];};
const plus=([a,b],[c,d])=>q(a*d+b*c,b*d),minus=([a,b],[c,d])=>q(a*d-b*c,b*d),times=([a,b],[c,d])=>q(a*c,b*d),over=([a,b],[c,d])=>q(a*d,b*c);
const pow=([a,b],k)=>q(a**BigInt(k),b**BigInt(k)),zero=q(0),one=q(1),sum=a=>a.reduce(plus,zero);
const nonneg=([a])=>a>=0n;
const mat=(a,b,c,d)=>[[q(a),q(b)],[q(c),q(d)]], Id=mat(1,0,0,1);
const map=(A,f)=>A.map((r,i)=>r.map((x,j)=>f(x,i,j)));
const add=(A,B)=>map(A,(x,i,j)=>plus(x,B[i][j])),sub=(A,B)=>map(A,(x,i,j)=>minus(x,B[i][j])),scale=(A,c)=>map(A,x=>times(x,c));
const mul=(A,B)=>map(A,(_,i,j)=>sum(A[i].map((x,k)=>times(x,B[k][j]))));
const det=A=>minus(times(A[0][0],A[1][1]),times(A[0][1],A[1][0]));
const inv=A=>scale([[A[1][1],times(q(-1),A[0][1])],[times(q(-1),A[1][0]),A[0][0]]],over(one,det(A)));
let checks=0;const ok=x=>{assert(x);checks++;},eq=(x,y)=>{assert.deepStrictEqual(x,y);checks++;};
const psd=A=>{eq(A[0][1],A[1][0]);ok(nonneg(A[0][0])&&nonneg(A[1][1])&&nonneg(det(A)));};
const M=12,ker=(x,t)=>over(plus(pow(x,t),pow(x,M-t)),plus(one,pow(x,M)));
for(let den=4;den<=16;den++)for(let n=2;n<den;n++)for(let v=1;v<=5;v++){
  const gaps=[one,q(n,den),q(n-1,den)];
  const atoms=[mat(2,-1,-1,1),mat(v+3,1,1,v+1),mat(v+1,2,2,v+4)];
  ok(mul(atoms[0],atoms[1])[0][1][0]!==mul(atoms[1],atoms[0])[0][1][0]);
  const G=t=>atoms.map((a,i)=>scale(a,ker(gaps[i],t))).reduce(add);
  for(let s=1;s<=3;s++)for(let d=1;s+2*d<=6;d++){
    const a=s+d,b=s+2*d,G0=G(s),G1=G(a),G2=G(b);
    eq(mul(G0,inv(G0)),Id);
    psd(sub(G0,G1));psd(sub(G2,mul(mul(G1,inv(G0)),G1)));
    for(const x of gaps){
      const r=over(ker(x,a),ker(x,s)),t=over(ker(x,b),ker(x,a));
      eq(times(r,t),over(ker(x,b),ker(x,s)));
      ok(nonneg(minus(over(ker(x,b),ker(x,s)),times(r,r))));
    }
    const lo=ker(gaps[1],s),eta=over(lo,q(4*v+20));
    psd(sub(scale(atoms[1],lo),scale(G0,eta)));
    const r=over(ker(gaps[1],a),lo),h=over(ker(gaps[2],a),ker(gaps[2],s));
    const A=scale(atoms[1],ker(gaps[1],a)), C=scale(atoms[2],ker(gaps[2],a));
    const er=times(r,eta),em=minus(one,eta),he=times(h,em);
    psd(sub(G1,scale(G0,er)));
    psd(sub(A,scale(G1,over(er,plus(er,em)))));
    psd(sub(scale(G1,over(he,plus(er,he))),C));
    eq(gaps.map(x=>times(over(ker(x,a),ker(x,s)),ker(x,s))),gaps.map(x=>ker(x,a)));
  }
}
console.log(checks+" exact finite odd reference transport checks");
