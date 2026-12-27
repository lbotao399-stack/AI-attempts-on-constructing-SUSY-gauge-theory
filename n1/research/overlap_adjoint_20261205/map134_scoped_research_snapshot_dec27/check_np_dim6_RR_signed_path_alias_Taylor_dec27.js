// Signed coordinate-order path moments and cumulative box alias checks, exact mod prime.
// Run node check.js. Pure finite jet algebra, no physical RG claim.
const P=1009,mod=x=>((x%P)+P)%P;
const pow=(a,n)=>{let b=mod(a),r=1;if(n<0){b=pow(b,P-2);n=-n;}while(n){if(n&1)r=mod(r*b);b=mod(b*b);n>>=1;}return r;};
const inv=a=>pow(a,P-2),rat=(a,b)=>mod(a*inv(b));
const assert=(x,m)=>{if(!x)throw Error(m);};
function perm(a){if(!a.length)return [[]];return a.flatMap((v,i)=>perm(a.slice(0,i).concat(a.slice(i+1))).map(q=>[v,...q]));}
const alphas=[];for(let i=0;i<4;i++){let a=[0,0,0,0];a[i]=1;alphas.push(a);for(let j=i;j<4;j++){let b=[...a];b[j]++;alphas.push(b);}}alphas.push([0,0,0,0]);
const S=(d,j)=>j===0?mod(d):j===1?mod(d*d*inv(2)):mod(d*(4*d*d-1)*inv(12));
const mom=(x,a)=>a.reduce((r,e,i)=>mod(r*pow(x[i],e)),1);
let ct=0;
for(const d of [[-3,2,0,1],[4,-3,2,-1],[0,0,0,0],[1,1,-1,-2],[-4,-2,3,0]])
for(const order of perm([0,1,2,3]))for(let mu=0;mu<4;mu++)for(const a of alphas){
 let x=[0,0,0,0],direct=0,closed=0;
 for(const nu of order){if(nu===mu){let sgn=Math.sign(d[mu]);for(let l=0;l<Math.abs(d[mu]);l++){
  let y=x.map(v=>mod(v));y[mu]=mod(x[mu]+sgn*rat(2*l+1,2));
  direct=mod(direct+sgn*mom(y,a));}
  closed=S(d[mu],a[mu]);for(let i=0;i<4;i++)if(i!==mu)closed=mod(closed*pow(x[i],a[i]));}
  x[nu]=d[nu];}
 assert(direct===closed,"signed midpoint coordinate formula");ct++;
}
// Cumulative two-stage box with 5 copies each, L=3 then3 => width9.
// At any nonprincipal 9th root z, every Taylor monomial in the two signed
// displacements of total degree <=3 vanishes: reserve >=2 full box copies.
let W=new Map([[0,1]]);for(let j=0;j<5;j++){let U=new Map;for(let [d,w] of W)for(let i=-1;i<=1;i++)U.set(d+i,mod((U.get(d+i)||0)+w));W=U;}
let roots=[];for(let z=2;z<P;z++)if(pow(z,9)===1)roots.push(z);assert(roots.length===8,"9th roots");
for(let z of roots)for(let a=0;a<=3;a++)for(let b=0;b<=3-a;b++){
 let v=0;for(let [d,w] of W)for(let [e,u] of W)v=mod(v+w*u*pow(d,a)*pow(e,b)*pow(z,d+3*e));
 assert(v===0,"reserved cumulative box alias zero");ct++;
}
console.log("PASS",ct,"exact signed path and cumulative alias comparisons");
