// Exact noncommuting quaternion path-factorization check for the
// actual primary pair-average operator. Small arithmetic patch only,
// not a selected physical block geometry or solution of the full fit.
const n=3,dim=4,N=n**dim;
const mul=(x,y)=>{let [a,b,c,d]=x,[e,f,g,h]=y;return [a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e]};
const cj=x=>[x[0],-x[1],-x[2],-x[3]],sum=(x,y)=>x.map((v,i)=>v+y[i]),zero=()=>[0n,0n,0n,0n],one=[1n,0n,0n,0n];
const coords=Array.from({length:N},(_,k)=>{let x=[];for(let j=0;j<dim;j++){x.push(k%n);k=Math.floor(k/n)}return x});
const at=x=>x.reduce((s,v,j)=>s+v*n**j,0);
function edge(x,i){let h=17+i;for(let a of x)h=37*h+a+3;let q=zero();q[h%4]=h%7<3?-1n:1n;return q;}
const f=coords.map((x,k)=>[BigInt(k%11-5),BigInt(k%7-2),BigInt(k%13-6),BigInt(k%3-1)]);
function path(x,z,pi){
 let y=x.slice(),v=one;
 for(let i of pi)while(y[i]!==z[i]){
  if(y[i]<z[i]){v=mul(v,edge(y,i));y[i]++;}
  else{y[i]--;v=mul(v,cj(edge(y,i)));}
 }
 return v;
}
// Unnormalized average on a line: final common factor n^-4 omitted.
function M_i(field,i){
 let out=coords.map(zero);
 for(let x of coords)if(x[i]===0){
  let z=x.slice(),g=one,prefix=[],m=zero();
  for(let j=0;j<n;j++){
   z[i]=j;prefix.push(g);m=sum(m,mul(field[at(z)],cj(g)));
   if(j+1<n)g=mul(g,edge(z,i));
  }
  for(let j=0;j<n;j++){z[i]=j;out[at(z)]=mul(m,prefix[j]);}
 }
 return out;
}
const perms=[];function perm(xs,a=[]){if(!xs.length){perms.push(a);return}for(let i=0;i<xs.length;i++)perm(xs.slice(0,i).concat(xs.slice(i+1)),a.concat([xs[i]]));}perm([0,1,2,3]);
let count=0;
for(let pi of perms){
 let out=f.slice();for(let i of pi.slice().reverse())out=M_i(out,i);
 for(let x of coords){
  let direct=zero();for(let z of coords)direct=sum(direct,mul(f[at(z)],cj(path(x,z,pi))));
  if(out[at(x)].some((v,i)=>v!==direct[i]))throw Error("pair vs axis factorization");count++;
 }
}
console.log("PASS",count,"noncommuting output/order sums; exact unnormalized n^4 pair weights.");
