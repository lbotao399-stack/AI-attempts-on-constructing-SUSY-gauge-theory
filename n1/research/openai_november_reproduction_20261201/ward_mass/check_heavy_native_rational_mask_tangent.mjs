const R=(a,b=1)=>[BigInt(a),BigInt(b)];
const sum=([a,b],[c,d])=>[a*d+c*b,b*d], mul=([a,b],[c,d])=>[a*c,b*d], sub=([a,b],[c,d])=>[a*d-c*b,b*d], div=([a,b],[c,d])=>c<0n?[-a*d,-b*c]:[a*d,b*c], cmp=([a,b],[c,d])=>a*d-c*b, sq=x=>mul(x,x);
const P=(n,k)=>[R(n*n-k*k,n*n+k*k),R(2*n*k,n*n+k*k)];
const one=R(1), zero=R(0);
function tangent(u,s,a,b){
 const rho=sq(u),e=sq(a),f=sum(mul(u,a),mul(s,b));
 const A=div(mul(f,b),s), K=div(mul(f,sub(div(u,a),div(s,b))),rho);
 const H=sub(mul(f,sub(div(a,u),div(b,s))),mul(e,K));
 if(cmp(A,zero)<=0||cmp(H,zero)>=0||cmp(K,zero)<=0)throw Error("bad tangent signs");
 return (rr,dd)=>sum(A,sum(mul(H,rr),mul(K,dd)));
}
function sharp(u,s,a,b){return cmp(a,u)>=0 ? one : sq(sum(mul(u,a),mul(s,b)));}
let checks=0;const pairs=[];for(let k=1;k<63;k++)pairs.push(P(64,k));
for(let i=1;i<pairs.length;i+=3)for(let j=1;j<pairs.length;j+=3){
 const [u,s]=pairs[i],[b,a]=pairs[j];
 if(cmp(a,u)>=0)continue;
 const t=tangent(u,s,a,b),rho=sq(u);
 if(cmp(t(rho,mul(rho,sq(a))),sharp(u,s,a,b))!==0n)throw Error("no equality at tangent anchor");
 checks++;
 for(let k=0;k<pairs.length;k+=2)for(let l=0;l<pairs.length;l+=2){
  const [x,y]=pairs[k],[h,z]=pairs[l],rr=sq(x),dd=mul(rr,sq(z));
  if(cmp(t(rr,dd),sharp(x,y,z,h))<0)throw Error("tangent not an upper bound");
  checks++;
 }
}
const [u,s]=P(44,9),[b,a]=P(23,1),t=tangent(u,s,a,b);
if(cmp(t(R(99,100),R(1,25)),R(121,500))>=0||cmp(t(R(4,5),R(1,10000)),R(121,500))>=0)throw Error("operational envelope");
if(cmp(mul(R(4,5),R(4,99)),sq(R(17,100)))<=0||cmp(mul(R(1,5),R(95,99)),sq(R(43,100)))<=0)throw Error("uniform envelope comparison");
console.log(checks+4+" exact rational comparisons, including operational direction and ratio separation");
