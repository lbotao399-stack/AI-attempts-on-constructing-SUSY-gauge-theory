// Exact algebra over F_1009 with sphere moments reduced from rationals.
const mod=1009,M=x=>(x%mod+mod)%mod;
let count=0;
const check=b=>{if(!b)throw Error("check "+count);count++};
const inv=a=>{let k=1;while(M(a*k)!==1)k++;return k};
const i3=inv(3);
const add=(v,w)=>v.map((x,j)=>M(x+w[j])),mul=(s,v)=>v.map(x=>M(s*x));
const dot=(v,w)=>M(v.reduce((s,x,j)=>s+x*w[j],0));
const cross=(v,w)=>v.map((x,j)=>M(v[(j+1)%3]*w[(j+2)%3]-v[(j+2)%3]*w[(j+1)%3]));
for(let a=-3;a<=3;a++)for(let x=-3;x<=3;x++)for(let r=-3;r<=3;r++){
const b=[a,r+1,x-2].map(M);
for(let z=0;z<3;z++)for(const sign of [-1,1]){
 const u=[0,0,0];u[z]=sign;
 const d=dot(u,b),c=cross(u,b);
 const raw=mul(2*(x*a+r*d),add(mul(x,b),mul(-r,add(mul(a,u),c))));
 const h0=mul(2*(x*x-i3*r*r)*a,b);
 const h1=mul(2*x*r,add(add(mul(-a*a,u),mul(-a,c)),mul(d,b)));
 const h2=mul(-2*r*r,add(mul(a,add(mul(d,u),mul(-i3,b))),mul(d,c)));
 const result=add(add(h0,h1),h2);for(let j=0;j<3;j++)check(raw[j]===result[j]);
}}
const deg=e=>e.reduce((a,b)=>a+b,0);
const mom=e=>{
 if(e.some(x=>x%2||x<0))return 0;
 let top=1,bot=1;
 for(let k=1;k<=deg(e)+1;k+=2)bot=M(bot*k);
 for(const a of e)for(let k=1;k<a;k+=2)top=M(top*k);
 return M(top*inv(bot));
};
const harmonics=[[[1,[1,0,0]]],[[1,[0,1,0]]],[[1,[0,0,1]]],[[1,[1,1,0]]],[[1,[0,1,1]]],[[1,[1,0,1]]],[[1,[2,0,0]],[-1,[0,2,0]]],[[1,[0,2,0]],[-1,[0,0,2]]]];
for(let a=0;a<=8;a++)for(let b=0;a+b<=8;b++)for(let c=0;a+b+c<=8;c++)for(const h of harmonics){
 const e=[a,b,c],k=deg(h[0][1]),N=deg(e);
 let lhs=0,rhs=0;
 for(const [s,f] of h){
  const g=e.map((x,j)=>x+f[j]),co=mom(g);
  lhs+=s*k*(k+1)*co;
  rhs-=s*N*k*co;
  for(let j=0;j<3;j++)if(e[j]&&f[j]){
   const q=g.slice();q[j]-=2;rhs+=s*e[j]*f[j]*mom(q);
  }
 }
 check(M(lhs-rhs)===0);
}
console.log(count+" exact quaternion decomposition and sphere Green checks");
