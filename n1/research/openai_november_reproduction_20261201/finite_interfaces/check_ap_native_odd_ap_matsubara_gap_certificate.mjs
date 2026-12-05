import assert from 'node:assert/strict';
const f=(n,d=1n)=>{n=BigInt(n);d=BigInt(d); if(!d)throw Error('denominator');if(d<0n){n=-n;d=-d}let a=n<0n?-n:n,b=d;while(b){[a,b]=[b,a%b]}return[n/a,d/a]};
const a=(x,y)=>f(x[0]*y[1]+y[0]*x[1],x[1]*y[1]);
const n=x=>f(-x[0],x[1]); const s=(x,y)=>a(x,n(y)); const m=(x,y)=>f(x[0]*y[0],x[1]*y[1]); const d=(x,y)=>f(x[0]*y[1],x[1]*y[0]);
const zero=f(0),one=f(1),two=f(2), sum=q=>q.reduce(a,zero); let checked=0;
const eq=(x,y)=>{assert.deepEqual(x,y);checked++};
const ge=(x,y)=>{assert.ok(s(x,y)[0]>=0n);checked++};
const cm=(x,y,h)=>[s(m(x[0],y[0]),m(f(h),m(x[1],y[1]))),a(m(x[0],y[1]),m(x[1],y[0]))];
function testPair(N,z,h,A,B){
 let pow=[one,zero]; const row=[zero,zero], weight=f(A**BigInt(N)+B**BigInt(N));
 for(let k=0;k<N;k++){const w=f(A**BigInt(N-k)*B**BigInt(k)+B**BigInt(N-k)*A**BigInt(k),2n);row[0]=a(row[0],m(pow[0],w));row[1]=a(row[1],m(pow[1],w));pow=cm(pow,z,h)}
 eq(pow,[f(-1),zero]);eq(row[0],d(weight,two));
 if(A*B===0n)eq(row[1],zero);
 else {const c=f(A*A+B*B,2n*A*B);eq(row[1],d(m(weight,z[1]),m(two,s(c,z[0]))))}
}
for(const [N,z,h] of [[2,[zero,one],1],[6,[zero,one],1],[10,[zero,one],1],[3,[f(1,2),f(1,2)],3],[9,[f(1,2),f(1,2)],3]])
 for(let A=0n;A<=6n;A++)for(let B=0n;B<=6n;B++)testPair(N,z,h,A,B);
for(let p=1;p<=8;p++)for(let q=p+1;q<=12;q++)for(let l=1;l<=6;l++){
 const y0=f(p,32),y1=f(q,32),y2=f(q+3,32),hi=f(l,4),lo=f(l,8), ys=[y0,y1,y2];
 const k=d(m(y1,a(hi,y2)),m(y2,a(hi,y1))), C=d(m(y0,y1),m(s(hi,lo),s(hi,lo)));
 const alpha=ys.map((yj,j)=>ys.filter((_,k)=>j!==k).reduce((r,yk)=>d(r,s(yk,yj)),d(m(m(m(C,y2),n(a(yj,lo))),a(hi,yj)),yj)));
 for(let kx=0;kx<=28;kx++){
  const x=f(kx,8), u=ys.map(y=>d(y,a(x,y))), l2=d(s(u[1],m(k,u[2])),s(one,k));
  const in2=s(hi,x)[0]>=0n, in3=in2&&s(x,lo)[0]>=0n;
  ge(in2?one:zero,l2);ge(in2?u[2]:zero,l2);
  const l3=sum(alpha.map((v,j)=>m(v,u[j])));
  eq(l3,d(m(m(m(C,u[2]),s(x,lo)),s(hi,x)),m(a(x,y0),a(x,y1))));
  ge(in3?u[2]:zero,l3);
 }
}
// Mixed 3-row sources at all observed transfer masses, including kernel atoms.
const atoms=[[f(0),[1,2,-1]],[f(1,3),[-2,0,3]],[f(3,4),[3,1,1]],[f(5),[3,-2,0]],[null,[11,12,-13]]];
const y1=f(1,16),y2=f(1,4),hi=f(1,2), k=d(m(y1,a(hi,y2)),m(y2,a(hi,y1)));
for(let i=-4;i<=4;i++)for(let j=-4;j<=4;j++)for(let l=-4;l<=4;l++){
 let K1=zero,K2=zero,W=zero;
 for(const [x,v] of atoms){const w=f((i*v[0]+j*v[1]+l*v[2])**2);if(x===null)continue;const L=m(w,d(y2,a(x,y2)));K1=a(K1,m(w,d(y1,a(x,y1))));K2=a(K2,L);if(s(hi,x)[0]>=0n)W=a(W,L);}
 ge(W,d(s(K1,m(k,K2)),s(one,k)));
}
// True separated transfer rows: on a rational ratio band test the exact minimum at its edge.
const thermal=(r,N,t)=>{const pow=(q,k)=>{let ans=one;for(let i=0;i<k;i++)ans=m(ans,q);return ans};return d(a(pow(r,t),pow(r,N-t)),a(one,pow(r,N)))};
for(const N of [6,12,24,36])for(const t of [1,N/3,N/2,2*N/3,N-1])for(let k=2;k<=5;k++){
 const edge=thermal(f(k),N,t);
 for(let p=1;p<=20;p++)for(let q=1;q<=10;q++)if(p>=q&&p<=k*q){
  const ratio=f(p,q);
  ge(thermal(ratio,N,t),edge);
  eq(thermal(ratio,N,t),thermal(d(one,ratio),N,t));
 }
}
console.log(JSON.stringify({exact_checks:checked}));
