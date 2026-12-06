// Host handler implementation for `examples/webapp/app.rowa` (supports async Promises via V8 JSPI!)
function renderNode(node) {
  const inner = node.text + node.children.map(renderNode).join("");
  return `<${node.tag}>${inner}</${node.tag}>`;
}

export default {
  Fetch: {
    async get(url) {
      // Real async Promise suspension & resumption via WebAssembly JSPI!
      await new Promise((resolve) => setTimeout(resolve, 5));
      const slug = url.replace("/items/", "").toUpperCase();
      return `[${slug}]`;
    },
  },
  Dom: {
    create(tag) {
      return { tag, text: "", children: [] };
    },
    setText(node, text) {
      node.text = text;
    },
    append(parent, child) {
      parent.children.push(child);
    },
    renderHtml(node) {
      return renderNode(node);
    },
  },
};
