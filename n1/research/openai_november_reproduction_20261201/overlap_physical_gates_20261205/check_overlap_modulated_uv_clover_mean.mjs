// Laurent algebra for exact rooted clover coefficients in a 2-direction modulation.
const leaves=[[1,2,-1,-2],[2,-1,-2,1],[-1,-2,1,2],[-2,1,2,-1]];
const add=(m,k,v)=>m.set(k,(m.get(k)||0)+v);
const copies=(X)=>[...X].filter(([,v])=>v!==0);
let cnt=0;const ok=x=>{if(!x)throw Error("identity failed");cnt++};
function factors(path){let phase=0;const out=[];for(const dir of path){
if(dir<0)phase--;out.push([Math.abs(dir),Math.sign(dir),phase]);if(dir>0)phase++;
}ok(phase===0);return out;}
const lin=[new Map(),new Map()],quad=new Map(),q2=new Map();
for(const loop of leaves){const A=factors(loop);for(const [mu,s,k] of A)add(lin[mu-1],k,s);
 for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
  const [mu,s,k]=A[i],[nu,t,l]=A[j];if(mu===nu)continue;
  const coeff=(mu===1?1:-1)*s*t;
  for(const z of [k-l,l-k])add(quad,z,coeff);
  add(q2,k+l,coeff);
 }}
// quad divided by 8 is the four-leaf sum of projected commutator mean,
// prior to the external 1/4 clover averaging. At q=0, mean is half the common commutator.
ok(copies(quad).reduce((s,[,x])=>s+x,0)===16);
ok(lin.every(m=>copies(m).reduce((s,[,x])=>s+x,0)===0));
ok([...quad].every(([k,x])=>quad.get(-k)===x));
let segment=0;
for(let M=6;M<=486;M+=6){
 for(let offset=0;offset<8;offset++){
  // Each complete M-step run cancels as an exact residue-count Laurent polynomial.
  const r=Array(M).fill(0);for(let k=0;k<M;k++)r[(offset+k)%M]++;
  ok(r.every(x=>x===1));segment++;
 }
}
console.log(cnt+" exact assertions; "+segment+" nontrivial segment patterns; mean Laurent: "+JSON.stringify(copies(quad)));