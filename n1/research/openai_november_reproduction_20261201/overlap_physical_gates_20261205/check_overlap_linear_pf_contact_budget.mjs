let n=0n;
for(let p=0n;p<=17n;p++)for(let q=0n;q<=17n;q++)for(let l=-17n;l<=17n;l++)for(let s=1n;s<=9n;s++){
let x=1n+s*p,y=1n+s*q,f=x*y+s*s*l*l;
if(f<1n+s*s*l*l||f<1n+s*(p>q?p:q))throw Error("linear contact");
n++;
}
// Inverse accretivity identity for arbitrary integral numerator 2x2 real matrices.
function mul(a,b){return [a[0]*b[0]+a[1]*b[2],a[0]*b[1]+a[1]*b[3],a[2]*b[0]+a[3]*b[2],a[2]*b[1]+a[3]*b[3]]}
function tr(a){return [a[0],a[2],a[1],a[3]]}
function add(a,b){return a.map((x,i)=>x+b[i]);}
for(let x=0n;x<8n;x++)for(let y=0n;y<8n;y++)for(let z=-8n;z<=8n;z++)for(let w=-8n;w<=8n;w++){
let a=[x,z,w,y], b=[y,-z,-w,x],k=x*y-z*w;
if(k===0n)continue;
let l=add(a,tr(a)),r=add(b,tr(b)).map(x=>x*k);
if(mul(mul(b,l),tr(b)).some((x,i)=>x!==r[i])||mul(mul(tr(b),l),b).some((x,i)=>x!==r[i]))throw Error("Re inverse");
n++;
}
console.log(String(n));