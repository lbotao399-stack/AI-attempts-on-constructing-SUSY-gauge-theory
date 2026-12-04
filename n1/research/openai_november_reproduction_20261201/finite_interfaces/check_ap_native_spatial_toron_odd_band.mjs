import assert from 'node:assert/strict';
// Rational physical energy cover: 3<pi<22/7, |mu|<=1.
assert(90*90<32*3*32*3);
assert(32*32*22*22+49<110*110*49);
assert(12*22*22+49<16*16*49);
assert(55<90-2*16&&110+2*16<145);
const c=(r=0n,i=0n)=>[r,i], add=(x,y)=>c(x[0]+y[0],x[1]+y[1]);
const mul=([r,i],[s,t])=>c(r*s-i*t,r*t+i*s), sc=(x,n)=>c(x[0]*n,x[1]*n);
const E=[97,97,7,9,4], D=1<<E.length, A=D/2;
const mat=(n,f)=>Array.from({length:n},(_,i)=>Array.from({length:n},(_,j)=>f(i,j)));
const bit=(x,k)=>(x>>k)&1, parity=(x,k)=>{
 let b=0;for(let j=0;j<k;j++)b^=bit(x,j);return b?-1n:1n;
};
const gamma=(k,t)=>mat(D,(i,j)=>{
 if(i!==(j^(1<<k)))return c();
 const p=parity(j,k);
 return t?c(0n,bit(j,k)?-p:p):c(p);
});
const plus=(x,y)=>mat(x.length,(i,j)=>add(x[i][j],y[i][j]));
const scale=(x,n)=>mat(x.length,(i,j)=>sc(x[i][j],n));
const mm=(x,y)=>{
 const z=mat(x.length,()=>c());
 for(let i=0;i<x.length;i++)for(let k=0;k<x.length;k++)if(x[i][k][0]||x[i][k][1])
 for(let j=0;j<x.length;j++)if(y[k][j][0]||y[k][j][1])z[i][j]=add(z[i][j],mul(x[i][k],y[k][j]));
 return z;
};
const ip=x=>mat(x.length,(i,j)=>mul(c(0n,1n),x[i][j]));
const pa=x=>mat(A,(i,j)=>x[i][j]); // B Clifford generators act trivially on spectator.
const h=j=>E.slice(0,4).reduce((s,e,k)=>s+e*bit(j,k),0);
let checks=0;
const u=plus(scale(gamma(0,0),3n),scale(gamma(1,1),4n));
const v=plus(scale(gamma(2,0),5n),scale(gamma(3,0),12n));
const w=plus(scale(gamma(2,1),12n),scale(gamma(3,1),5n));
const v1=gamma(4,0),w1=gamma(4,1);
const v0w0=ip(mm(mm(pa(u),pa(v)),pa(w)));
for(let a=0n;a<=5n;a++)for(let b=-4n;b<=4n;b++){
 const V=plus(v,scale(v1,a)), W=plus(w,scale(w1,b));
 const U=ip(mm(mm(u,V),W));
 // 1:2^(-4) exact thermal spectator occupation probabilities.
 const Q=mat(A,(i,j)=>add(sc(U[i][j],16n),U[i+A][j+A]));
 const known=plus(scale(v0w0,17n),scale(pa(u),-15n*a*b));
 for(let i=0;i<A;i++)for(let j=0;j<A;j++){
   assert.deepEqual(Q[i][j],known[i][j]); checks++;
   const z=Q[i][j];if(z[0]||z[1]){assert(55<Math.abs(h(i)-h(j))&&Math.abs(h(i)-h(j))<145);checks++;}
 }
 let norm=0n, base=0n, cross=0n;
 for(let i=0;i<A;i++)for(let j=0;j<A;j++){
   for(let t=0;t<2;t++){
     norm+=Q[i][j][t]**2n;base+=v0w0[i][j][t]**2n;
     cross+=v0w0[i][j][t]*u[i][j][t];
   }
 }
 assert.equal(cross,0n); assert.equal(base,BigInt(A)*25n*169n**2n);
 assert(norm>=17n**2n*base); checks+=3;
}
console.log(checks+' exact spatial toron projected CAR checks');
