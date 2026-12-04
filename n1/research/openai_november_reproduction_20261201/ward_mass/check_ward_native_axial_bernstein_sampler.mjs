import assert from 'node:assert/strict';
const gcd=(a,b)=>b?gcd(b,a%b):(a<0n?-a:a);
const Q=(a,b=1n)=>{a=BigInt(a);b=BigInt(b);if(b<0n){a=-a;b=-b}const d=gcd(a,b);return[a/d,b/d]};
const plus=([a,b],[c,d])=>Q(a*d+c*b,b*d), neg=([a,b])=>[-a,b], sub=(a,b)=>plus(a,neg(b));
const mul=([a,b],[c,d])=>Q(a*c,b*d), div=([a,b],[c,d])=>Q(a*d,b*c), abs=([a,b])=>[a<0n?-a:a,b];
const ge=([a,b],[c,d])=>a*d>=c*b, pow=(a,n)=>Q(a[0]**BigInt(n),a[1]**BigInt(n));
const choose=(n,k)=>{let v=1n;if(k>n||k<0)return 0n;for(let j=1;j<=k;j++)v=v*BigInt(n-j+1)/BigInt(j);return v};
const z=Q(0), one=Q(1), int=Q;
const reduce=a=>a.reduce(plus,z), mx=(a,b)=>ge(a,b)?a:b, mn=(a,b)=>ge(a,b)?b:a;
const coeff=(N,m,k)=>{const out=Array.from({length:m+1},()=>Array.from({length:k+1},()=>z));for(const [i,j,q] of N)out[i][j]=plus(out[i][j],q);return out};
const times=(A,B)=>{
 const m=new Map();
 for(const [i,j,x] of A)for(const [k,l,y] of B){const h=(i+k)*100+j+l; m.set(h,plus(m.get(h)??z,mul(x,y)));}
 return [...m].filter(([_,x])=>x[0]!==0n).map(([h,x])=>[Math.floor(h/100),h%100,x]);
};
const power=(A,n)=>n===0?[[0,0,one]]:times(power(A,n-1),A);
const ep=(A,t,z)=>reduce(A.map(([i,j,k])=>mul(k,mul(pow(t,i),pow(z,j)))));
function change(A,a,b,c,d,N,K) {
 const bin=(i,r,x,h)=>mul(int(choose(i,r)),mul(pow(x,i-r),pow(h,r)));
 const u=coeff(A.flatMap(([i,j,x])=>Array.from({length:i+1},(_,r)=>Array.from({length:j+1},(_,s)=>[r,s,mul(x,mul(bin(i,r,a,sub(b,a)),bin(j,s,c,sub(d,c))))]))).flat(),N,K);
 const sparse=u.flatMap((ar,r)=>ar.map((q,k)=>[r,k,q])).filter(([_,__,q])=>q[0]!==0n);
 const U=Array.from({length:N+1},(_,i)=>Array.from({length:N+1},(_,j)=>Q(choose(i,j),choose(N,j))));
 const V=Array.from({length:K+1},(_,i)=>Array.from({length:K+1},(_,j)=>Q(choose(i,j),choose(K,j))));
 return U.map((ab,i)=>V.map((ac,j)=>reduce(sparse.map(([r,k,q])=>mul(q,mul(ab[r],ac[k]))))));
}
const xN=[[0,0,one],[2,0,neg(one)]], yN=[[1,1,int(2)]], dN=[[0,0,one],[2,0,one]];
const cases=[
 [2,[[[0,0,int(1)],[0,1,int(1)]],[[0,0,int(1)],[0,1,int(-1)]]]],
 [4,[[[4,0,int(-2)],[1,3,int(9)],[1,0,int(-3)],[0,0,Q(3,5)]],[[2,0,int(5)],[0,2,int(-1)],[3,1,Q(-1,3)]]]],
 [10,[[[0,10,int(3)],[5,0,int(-1)],[3,2,int(4)],[0,0,Q(-2,7)]],[[2,1,int(-1)],[7,1,int(3)],[0,0,Q(2,9)]],[[0,0,int(8)]]]]
];
const br=(n,i,w)=>mul(int(choose(n,i)),mul(pow(w,i),pow(sub(one,w),n-i)));
let checks=0;
for(const [d,rows] of cases)for(const sg of [-1,1])for(const [a,b] of [[z,one],[z,Q(1,8)],[Q(2,5),Q(5,7)],[Q(9,10),one]])for(const [c,e] of [[int(-1),one],[int(-1),Q(-1,3)],[Q(-1,3),Q(3,4)]]){
 const denominator=power(dN,d);
 const numerators=rows.map(row=>row.flatMap(([i,j,q])=>times(times(power(xN,i),power(yN,j)),power(dN,d-i-j)).map(([a,b,v])=>[a,b,mul(v,mul(q,int(sg**i)))])));
 const W=change(denominator,a,b,c,e,2*d,d), R=numerators.map(p=>change(p,a,b,c,e,2*d,d));
 const ratio=R.map(r=>r.map((ar,i)=>ar.map((q,j)=>div(q,W[i][j]))));
 const sgRow=rows.map((_,j)=>ge(ep(numerators[j],a,c),z)?one:neg(one));
 const controls=W.flatMap((ar,i)=>ar.map((w,j)=>{assert.ok(w[0]>0n);checks++;return ratio.map(arr=>arr[i][j]);}));
 const sumAbs=vs=>reduce(vs.map(abs)), lin=vs=>reduce(vs.map((q,j)=>mul(q,sgRow[j])));
 const U=controls.map(sumAbs).reduce(mx), L=controls.map(lin).reduce(mn);
 const Uold=reduce(rows.map((_,j)=>controls.map(v=>abs(v[j])).reduce(mx)));
 assert.ok(ge(Uold,U));checks++;
 if(rows===cases[0][1]&&a===z&&b===one&&c[0]===-1n&&e===one){
  assert.deepEqual(U,int(2));assert.deepEqual(L,int(2));assert.deepEqual(Uold,int(4));checks+=3;
 }
 for(const u of [z,Q(1,7),Q(2,5),one])for(const v of [z,Q(3,8),Q(6,7),one]){
  const t=plus(a,mul(sub(b,a),u)), y=plus(c,mul(sub(e,c),v)), D=ep(denominator,t,y);
  const actual=numerators.map((N,j)=>div(ep(N,t,y),D));
  const wt=W.map((ar,i)=>ar.map((w,k)=>mul(div(w,D),mul(br(2*d,i,u),br(d,k,v)))));
  assert.deepEqual(reduce(wt.flat()),one);checks++;
  for(let j=0;j<actual.length;j++){
   assert.deepEqual(actual[j],reduce(wt.flatMap((ar,a)=>ar.map((w,b)=>mul(w,ratio[j][a][b])))));checks++;
  }
  assert.ok(ge(U,sumAbs(actual)));assert.ok(ge(sumAbs(actual),L));checks+=2;
 }
}
console.log(checks+' exact joint rational Bernstein checks');
