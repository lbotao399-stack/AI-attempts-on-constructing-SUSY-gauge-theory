// Exact BigInt regression for the literal November forward predictor
// (8.35), restricted to the ORIGINAL affine radial curvature test.
// No beta, gauge noise, physical source fit or selected trajectory is set.
const perm=[];function perms(a,b=[]){if(!a.length){perm.push(b);return}for(let i=0;i<a.length;i++)perms(a.slice(0,i).concat(a.slice(i+1)),b.concat([a[i]]))}
perms([0,1,2,3]);const v=(...x)=>x.map(BigInt),num=x=>BigInt(x),add=(a,b)=>a.map((x,i)=>x+b[i]),sc=(a,x)=>a.map(y=>y*x),basis=i=>[0,1,2,3].map(j=>num(i===j)),form=(a,B,b)=>a.reduce((s,u,i)=>s+u*b.reduce((z,w,j)=>z+B[i][j]*w,0n),0n);
function pInt2(x,u,B,pi){let z=x.slice(),sum=0n;
 for(let i of pi){let delta=u[i]-z[i];sum+=delta*form(z,B,basis(i));z[i]=u[i]}return sum}
let pairs=0,bonds=0,curls=0;
for(let i0=0;i0<4;i0++)for(let j0=i0+1;j0<4;j0++){
 let B=Array.from({length:4},()=>Array(4).fill(0n));B[i0][j0]=1n;B[j0][i0]=-1n;
 for(let t=0;t<29;t++){
  let x=v(t%5-2,t%7-3,t%3-1,1-t%4),u=v(t%4-1,2-t%5,t%7-3,t%6-3);
  let total=perm.reduce((z,p)=>z+pInt2(x,u,B,p),0n);if(total!==24n*form(x,B,u))throw Error("path average");pairs++;
 }
 for(let LL of [3n,9n,27n])for(let J of [6,7]){
  // Exact one-dimensional centered convolution law. 4D product weights
  // preserve exact mean root in each axis; no explicit huge 4D patch sum.
  let w=new Map([[0n,1n]]),r=(LL-1n)/2n;
  for(let j=0;j<J;j++){let next=new Map();for(let [x,n] of w)for(let z=-r;z<=r;z++)next.set(x+z,(next.get(x+z)||0n)+n);w=next}
  let W=0n,X=0n;for(let [x,n] of w){W+=n;X+=x*n}if(W!==LL**BigInt(J)||X!==0n)throw Error("centering");
  // (8.35) gives uniformly centered h2=c^T B x after path-order
  // average. Root value automatically zero; for arbitrary shifted
  // root origin choose c and x in that translated frame.
  function h2(c,x){return form(c,B,x)}
  function rootedSample2(y,axis,x){let c=sc(y,LL),d=add(c,sc(basis(axis),LL)),z=add(x,sc(basis(axis),LL));
   return h2(c,x)+LL*form(x,B,basis(axis))-h2(d,z)}
  function Q2(y,i){let c=sc(y,LL),zero=rootedSample2(y,i,c),acc=zero*W;
   // Sample differential is affine in x; use each exact 1D marginal.
   for(let a=0;a<4;a++){let s=0n;for(let [z,n] of w)s+=n*(rootedSample2(y,i,add(c,sc(basis(a),z)))-zero);acc+=s}
   if(acc%W!==0n)throw Error("weighted average nonintegral");let got=acc/W,want=LL*LL*form(y,B,basis(i));if(got!==want)throw Error("rooted forward derivative");bonds++;return got}
  const y=v(2,-1,3,0);
  function edge2(z,a,s){if(s===1)return Q2(z,a);return -Q2(add(z,sc(basis(a),-1n)),a)}
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)for(let s of [-1,1])for(let t of [-1,1]){
   let z=y.slice(),sum=0n;
   for(let [a,e] of [[i,s],[j,t],[i,-s],[j,-t]]){sum+=edge2(z,a,e);z=add(z,sc(basis(a),BigInt(e)))}
   if(sum!==2n*LL**2n*BigInt(s*t)*B[i][j])throw Error("coarse circulation");curls++;
  }
 }
}
console.log("PASS",pairs,"order-averaged affine paths;",bonds,"rooted bond means;",curls,"oriented loop first jets.");
