// Exact algebraic facts used in the native short-separation AP analysis.
let checks=0;function ok(x){if(!x)throw Error("native short-separation fixture");checks++}
const pc=x=>x?1+pc(x&(x-1)):0;
function gp([s,a],[t,b]){let n=0;for(let i=0;i<4;i++)if(a&(1<<i))n+=pc(b&((1<<i)-1));return [s*t*(n%2?-1:1),a^b];}
const g=i=>[1,1<<i];
ok(JSON.stringify([g(1),g(1),g(1),g(0)].reduce(gp,[1,0]))===JSON.stringify([-1,3]));
for(const p of [1009,1013,1019]){
 const r=x=>(x%p+p)%p, iv=x=>{for(let a=1;a<p;a++)if(r(a*x)===1)return a;throw Error("inverse");};
 // zero-momentum polar solver: V=-1, Y=-4 gamma1, Sigma=1, L=gamma1.
 const Y=r(-4),Z=r(Y*iv(2)),L=r(-Z*iv(2));ok(L===1);
 for(let b=3;b<30;b+=2)for(let x=-6;x<=6;x++)for(let j=0;j<5;j++){
   const v=i=>r((i+8)**j);
   let direct=0;for(let k=x;k<x+b;k++)direct=r(direct+v(k+1)-v(k-1));
   const bd=r(v(x+b)+v(x+b-1)-v(x)-v(x-1));ok(direct===bd);
 }
 // two dipoles agree with a factor four on a smooth rescaled test:
 for(let x=-6;x<=6;x++)for(let C=-12;C<=12;C++){
   const u=i=>r(C*(i-x)+3);
   ok(r(u(x+1)-u(x-1)+u(x+1)-u(x-1))===r(4*C));
 }
}
for(let q=17;q<=129;q++)for(let K=2;K<=15;K++){
 // dyadic rows: geometric shell factors after arbitrary integration by parts.
 let a=0n;for(let j=0;j<=K;j++)a+=BigInt(q)**BigInt(K-j);
 ok(BigInt(q-1)*a===BigInt(q)**BigInt(K+1)-1n);
}
console.log(checks+" exact native Clifford, Sylvester, dipole and boundary-telecope checks.");
