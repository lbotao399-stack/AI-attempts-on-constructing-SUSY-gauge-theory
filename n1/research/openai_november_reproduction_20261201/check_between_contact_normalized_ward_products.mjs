// Exact decimal interval transport of the certified six physical contacts.
const I=["11.293874099427762","-4.064248681055289","-15.971983944057193","11.389496680266133","4.734476815545967","-4.687208005020645"];
const C=[["-1.891339","-1.891292"],["-.464730","-.464713"],["2.490625","2.490691"],["1.015119","1.015165"],["-1.176745","-1.176724"],["-.494405","-.494385"]];
const scale=10n**18n;
function parse(s){const neg=s[0]==="-";if(neg)s=s.slice(1);const [i,f=""]=s.split(".");return (BigInt(i||"0")*scale+BigInt(f.padEnd(18,"0")))*(neg?-1n:1n);}
const A=I.map(s=>[parse(s)-1000000n,parse(s)+1000000n]), B=C.map(x=>x.map(parse)), V=[".978283",".978284"].map(parse);
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]],neg=a=>[-a[1],-a[0]];
const mul=(a,b)=>{const v=a.flatMap(x=>b.map(y=>x*y));return [v.reduce((x,y)=>x<y?x:y),v.reduce((x,y)=>x>y?x:y)]};
const p=[mul(B[1],A[2]),mul(A[1],B[2]),neg(mul(B[0],A[3])),neg(mul(A[0],B[3]))].reduce(add), d=[mul(B[4],A[1]),mul(A[4],B[1]),mul(B[5],A[0]),mul(A[5],B[0])].reduce(add);
function test(u,l,h){const a=2n*u[0],b=2n*u[1],v=mul(V,V);if(a*scale<=parse(l)*v[1]||b*scale>=parse(h)*v[0])throw Error("not in bracket");}
test(p,"15.412","15.417");test(d,"12.253","12.255");
console.log("native omitted between-level drift brackets (in units 1e-33): +[15.412,15.417] for P/V², −[12.253,12.255] for delta/V²");
